import TwoAxisHelicoid.PaperAFiniteIntrinsicControlWindowInAnyRemoteSecondaryNormalizationGivesAFixedAllMaterialCurvatureBoundAndAnOpenNeighborhoodFreeOfSecondaryConcentrationsAtItsLimitPoint
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem a_finite_intrinsic_window_with_any_fixed_relative_curvature_bound_at_a_moving_mark_excludes_its_limit_from_the_actual_secondary_curvature_singular_set {A K:ℝ}(Ap:0<A)(Kp:0<K)
    (s:PaperSurface)(l:Ultrafilter ℕ){a c:ℕ→ℝ}(p:ℕ→s.carrier)(o:ℕ→E3){w y:E3}(nz:w≠0)
    (ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y)→
    (∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (A/c i)→κ i u≤K*c i)→
    y∉ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ) := by
  intro X κ Z pw zy cap hit
  let b:=fun i=>K*c i
  have bg:Tendsto b (l:Filter ℕ) atTop:=grow.const_mul_atTop Kp
  have eq(i:ℕ)(u:s.carrier):b i • (X i u-o i)=K • Z i u:=by rw [smul_smul]
  have loc:Tendsto (fun i=>b i • (X i (p i)-o i)) (l:Filter ℕ) (𝓝 (K • y)):=by
    simpa only [eq] using zy.const_smul K
  have cb:∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u ((A*K)/b i)→κ i u≤2*b i:=by
    filter_upwards [cap,grow.eventually_gt_atTop 0] with i f ci u path
    have fit:A*K/b i=A/c i:=by dsimp only [b];field_simp
    have pos:0<b i:=mul_pos Kp ci
    have bound:=f u (fit ▸ path)
    exact bound.trans (by change b i≤2*b i;linarith only [pos])
  obtain ⟨β,bp,H,hp,test⟩:=a_fixed_intrinsic_curvature_window_at_a_moving_remote_mark_gives_actual_spatial_curvature_control_and_excludes_all_true_secondary_concentrations_in_a_fixed_neighborhood_of_its_limit (mul_pos Ap Kp)
  obtain ⟨event,_⟩:=test s l p o nz ap az bg pw loc cb
  have eps:0<β/K:=div_pos bp Kp
  have hot:=hit (β/K) eps (K*H)
  have no:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [hot,event,grow.eventually_gt_atTop 0] with i ⟨u,near,high⟩ bound ci
    simp only [inv_inv] at near
    change dist (Z i u) y<β/K at near
    have d:= (lt_div_iff₀ Kp).mp near
    have broad:=bound u (by rw [eq,dist_smul₀,Real.norm_of_nonneg Kp.le,mul_comm];exact d.le)
    change (K*c i)⁻¹*κ i u≤H at broad
    change K*H<(c i)⁻¹*κ i u at high
    rw [mul_inv, mul_assoc,←div_eq_inv_mul,div_le_iff₀ Kp,mul_comm H K] at broad
    exact high.not_ge broad
  exact no.exists.elim (fun _ f=>f)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_intrinsic_window_with_any_fixed_relative_curvature_bound_at_a_moving_mark_excludes_its_limit_from_the_actual_secondary_curvature_singular_set
