import TwoAxisHelicoid.PaperEveryTrueOffOriginCoreWithGrowingCurvatureControlHasArbitrarilyLargeRadiusTimesCurvatureAtSomeBoundedPointOfItsOwnNormalization
import TwoAxisHelicoid.PaperAnyDivergingSequenceOfCurvatureCoresWithGrowingIntrinsicControlAtANonzeroOriginalSpatialLimitHasAnEntireEmbeddedPointedPlaneWithExactMaterialCurvatureOnThePrescribedUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Filter Metric Topology Set
open scoped Topology Manifold ContDiff

/-- Exact curvature recovery along all material marks transfers the local area
contradiction onto the very same pointed plane. Its own principal curvature cannot
decay reciprocally at spatial infinity in all directions. -/
theorem the_actual_principal_curvature_of_every_remote_growing_control_pointed_plane_has_unbounded_regularized_radius_product
    (s:PaperSurface)(l:Ultrafilter ℕ){a c:ℕ→ℝ}(ap:∀i,0<a i)(cp:∀i,0<c i)
    (shr:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop)(q:ℕ→s.carrier){z:E3}(nz:z≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let W:=fun i (w:s.carrier)=>a i • X w
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    Tendsto (fun i=>W i (q i)) (l:Filter ℕ) (𝓝 z) →
    (∀ᶠ i in (l:Filter ℕ),κ i (q i)=c i) →
    let b:=fun i=>a i*c i
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let μ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    (∀T>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖Z i w‖<T→μ i w≤2) →
    ∀{F:ℂ→E3}{k:ℂ→ℝ},range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀(u:ℂ)(v:ℕ→s.carrier),Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)) →
          Tendsto (fun i=>μ i (v i)) (l:Filter ℕ) (𝓝 (k u))) →
    ∀H:ℝ,∃u:ℂ,H<(1+‖F u‖)*k u:=by
  classical
  intro X W κ loc same b Z μ cap F k trace cv H
  have ctrl(M:ℝ)(mp:0<M):∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,HasShortPhysicalPath (W i) (q i) w (M/c i)→κ i w≤2*c i:=by
    filter_upwards [cap (M+1) (by positivity)] with i bound w short
    have ai:=ap i
    have ci:=cp i
    have bi:0<b i:=mul_pos ai ci
    have eq:‖Z i w‖=c i*dist (W i w) (W i (q i)):=by
      simp only [Z,W,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg bi.le,Real.norm_of_nonneg ai.le,b];ring
    have inside:‖Z i w‖<M+1:=by
      have t:dist (W i w) (W i (q i))*c i≤M:=(le_div_iff₀ ci).mp short.dist_le
      rw [eq,mul_comm];linarith only [t]
    have h:=bound w inside
    have cur:μ i w=κ i w/c i:=by
      have d:=positive_surface_dilation_curvature s.regular_charts s.minimal bi 0 w
      have e:=positive_surface_dilation_curvature s.regular_charts s.minimal ai 0 w
      simp only [sub_zero] at d e
      change surfaceCurvatureScale (fun x=>b i • s.position x) w=surfaceCurvatureScale (fun x=>a i • s.position x) w/c i
      rw [d,e,div_div]
    rw [cur] at h
    exact (div_le_iff₀ ci).mp h
  have lower:=every_growing_window_off_origin_curvature_core_has_arbitrarily_large_regularized_radius_times_curvature_on_a_fixed_normalized_spatial_window s ap cp shr grow q nz loc same ctrl (H+1)
  obtain ⟨T,ok⟩:=lower.exists
  let v:=fun i=>if h:∃w:s.carrier,‖Z i w‖≤5*T ∧ H+1<(1+‖Z i w‖)*μ i w then h.choose else q i
  have good:∀ᶠ i in (l:Filter ℕ),‖Z i (v i)‖≤5*T ∧ H+1<(1+‖Z i (v i)‖)*μ i (v i):=by
    filter_upwards [ok] with i hi
    change ∃w:s.carrier,‖Z i w‖≤5*T ∧ H+1<(1+‖Z i w‖)*μ i w at hi
    simpa only [v,dite_eq_left hi] using hi.choose_spec
  have bounded:∀ᶠ i in (l:Filter ℕ),Z i (v i)∈closedBall (0:E3) (5*T):=good.mono fun _ h=>mem_closedBall_zero_iff.mpr h.1
  obtain ⟨x,_,reach⟩:=(isCompact_closedBall (0:E3) (5*T)).ultrafilter_le_nhds' (l.map (fun i=>Z i (v i))) bounded
  have hit:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 x):=reach
  have tr:x∈materialSetTrace l (fun i=>range (Z i)):=materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (v i)) hit
  obtain ⟨u,eq⟩:=trace.symm ▸ tr
  rw [←eq] at hit
  have law:Tendsto (fun i=>(1+‖Z i (v i)‖)*μ i (v i)) (l:Filter ℕ) (𝓝 ((1+‖F u‖)*k u)):=(tendsto_const_nhds.add hit.norm).mul (cv u v hit)
  have val:H+1≤(1+‖F u‖)*k u:=le_of_tendsto_of_tendsto tendsto_const_nhds law (good.mono fun _ h=>h.2.le)
  exact ⟨u,by linarith only [val]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_principal_curvature_of_every_remote_growing_control_pointed_plane_has_unbounded_regularized_radius_product
