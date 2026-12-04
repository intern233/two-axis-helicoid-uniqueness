import TwoAxisHelicoid.PaperMetricDominationRadialCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For every missing center, the two nonexpanding radial observables exclude
convergence to that center. No countability or discreteness assumption on the
set of bad centers is needed. Regular plaques capture all remaining limits. -/
theorem complete_metric_of_all_boundary_centers {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (X:M→E3) {B:Set E3} (base:B.Nonempty)
    (away:∀ o∈B,∀ p:M,X p-o≠0)
    (control:∀ o∈B,letI:=intrinsicSurfaceMetric g
      LipschitzWith 1 (fun p=>Real.log ‖X p-o‖) ∧
        LipschitzWith 1 (fun p=>(1/2:ℝ) • (‖X p-o‖⁻¹ • (X p-o))))
    (charts:∀ z∈closure (range X),z∉B→∃ η b:ℝ,0<η ∧ 0<b ∧ ∀ p:M,dist (X p) z<η →
      ∃ (r:ℝ) (f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
      p∈f '' ball 0 r ∧ ∀ w:ℂ,dist w 0=r → b≤dist (X (f w)) (X p)) :
    DifferentialGeometry.RiemannianMetricComplete g := by
  let _ := intrinsicSurfaceMetric g
  obtain ⟨o,ob⟩:=base
  have complete:CompleteSpace M:=by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cu
    obtain ⟨z,_,conv,tube⟩:=radial_coordinates_control_physical_tubes (away o ob) (control o ob).1 (control o ob).2 cu
    have phys:Tendsto (X ∘ u) atTop (𝓝 (z+o)):=by
      change Tendsto (fun j=>X (u j)) atTop (𝓝 (z+o))
      have c:=conv.add_const o
      simpa only [Function.comp_apply,sub_add_cancel] using c
    have outside:z+o∉B:=by
      intro inB
      obtain ⟨w,nz,cw,_⟩:=radial_coordinates_control_physical_tubes
        (away (z+o) inB) (control (z+o) inB).1 (control (z+o) inB).2 cu
      have cn:Tendsto (fun j=>X (u j)-(z+o)) atTop (𝓝 0):=by
        simpa only [sub_self,Function.comp_apply] using phys.sub_const (z+o)
      exact nz (tendsto_nhds_unique cw cn)
    have member:z+o∈closure (range X):=isClosed_closure.mem_of_tendsto phys
      (.of_forall fun j=>subset_closure (mem_range_self (u j)))
    apply cauchy_converges_in_regular_plaque X cu _ (intrinsicSurfaceMetric_short_paths g) (charts _ member outside)
    intro e ep
    obtain ⟨d,dp,n,prox⟩:=tube e ep
    refine ⟨d,dp,n,fun j hj q hq=>?_⟩
    have h:=prox j hj q hq
    change dist (X q-o) z<e at h
    rw [dist_eq_norm] at h ⊢
    rwa [show X q-(z+o)=(X q-o)-z by abel]
  exact ⟨complete⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complete_metric_of_all_boundary_centers
