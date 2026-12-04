import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry InnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A physical limit of a Cauchy sequence in a length metric belongs to the
closure of one connected component in every sufficiently small ambient
window. This rules out a chamber boundary point even if the whole surface
accumulates extrinsically there. -/
theorem cauchy_physical_limit_in_one_local_component {M V:Type*} [MetricSpace M] [MetricSpace V]
    {X:M→V} (cx:Continuous X) {u:ℕ→M} (cauchy:CauchySeq u) {z:V}
    (conv:Tendsto (X ∘ u) atTop (𝓝 z))
    (near:∀ e:ℝ,0<e → ∃ d:ℝ,0<d ∧ ∃ N:ℕ,∀ n≥N,∀ q:M,dist q (u n)<d → dist (X q) z<e)
    (paths:∀ p q:M,∀ d:ℝ,dist q p<d → ∃ γ:Path p q,∀ t,dist (γ t) p<d)
    {U:Set V} (win:U∈𝓝 z) :
    ∃ K:Set V,IsPreconnected K ∧ K⊆U∩range X ∧ z∈closure K := by
  obtain ⟨e,ep,inc⟩:=Metric.mem_nhds_iff.mp win
  obtain ⟨d,dp,N,prox⟩:=near e ep
  obtain ⟨m,pair⟩:=Metric.cauchySeq_iff.mp cauchy d dp
  let k:=max m N
  let V₀:=U∩range X
  let K:=connectedComponentIn V₀ (X (u k))
  refine ⟨K,isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _,mem_closure_of_tendsto conv ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨γ,image⟩:=paths (u k) (u n) d (pair n ((le_max_left _ _).trans hn) k (le_max_left _ _))
  let F:=γ.map cx
  have contained:range F⊆V₀:=by
    rintro _ ⟨t,rfl⟩
    exact ⟨inc (prox k (le_max_right _ _) _ (image t)),⟨γ t,rfl⟩⟩
  exact (isConnected_range F.continuous).isPreconnected.subset_connectedComponentIn F.source_mem_range contained F.target_mem_range

/-- In a strict halfspace, the radial metric is complete if positive-height
points have regular intrinsic plaques and the immersed image avoids a leaf
that traps every local connected component near each regular boundary
point. No extrinsic properness at the boundary is required. -/
theorem radial_metric_complete_of_positive_plaques_and_chamber_barrier {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (g.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    {m:E3} (side:∀ q,0 < inner ℝ (X q) m) {Λ:Set E3} (avoids:∀ q,X q∉Λ)
    (barrier:∀ z:E3,inner ℝ z m=0 → z≠0 →
      ∃ U:Set E3,U∈𝓝 z ∧ ∀ K:Set E3,K⊆U → IsPreconnected K →
        (∀ w∈K,0 < inner ℝ w m) → Disjoint K Λ → z∉closure K)
    (charts:∀ z:E3,0 < inner ℝ z m → ∃ η b:ℝ,0<η ∧ 0<b ∧ ∀ p:M,dist (X p) z<η →
      ∃ (r:ℝ) (f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
      p∈f '' ball 0 r ∧ ∀ w:ℂ,dist w 0=r → b≤dist (X (f w)) (X p)) :
    DifferentialGeometry.RiemannianMetricComplete g := by
  let _:=intrinsicSurfaceMetric g
  have away(q:M):X q≠0:=by intro hz;have h:=side q;simp [hz] at h
  have complete:CompleteSpace M:=by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cu
    obtain ⟨lr,ld⟩:=intrinsic_radial_coordinates_lipschitz g smooth away speed
    obtain ⟨z,nz,conv,tube⟩:=radial_coordinates_control_physical_tubes away lr ld cu
    have ct:Continuous (fun v:E3=>inner ℝ v m):=continuous_id.inner continuous_const
    have lim:Tendsto (fun n=>inner ℝ (X (u n)) m) atTop (𝓝 (inner ℝ z m)):=ct.continuousAt.tendsto.comp conv
    have nonnegative:0 ≤ inner ℝ z m:=ge_of_tendsto' lim (fun n=>(side (u n)).le)
    rcases lt_or_eq_of_le nonnegative with pos|zero
    · exact cauchy_converges_in_regular_plaque X cu tube (intrinsicSurfaceMetric_short_paths g) (charts z pos)
    · obtain ⟨U,win,fence⟩:=barrier z zero.symm nz
      obtain ⟨K,conn,sub,cl⟩:=cauchy_physical_limit_in_one_local_component smooth.continuous cu conv tube
        (intrinsicSurfaceMetric_short_paths g) win
      exfalso
      apply fence K (fun _ h=>(sub h).1) conn _ _ cl
      · intro y hy
        obtain ⟨q,eq⟩:=(sub hy).2
        exact eq ▸ side q
      · apply Set.disjoint_left.mpr
        intro y hy
        obtain ⟨q,eq⟩:=(sub hy).2
        exact eq ▸ avoids q
  exact ⟨complete⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_metric_complete_of_positive_plaques_and_chamber_barrier
