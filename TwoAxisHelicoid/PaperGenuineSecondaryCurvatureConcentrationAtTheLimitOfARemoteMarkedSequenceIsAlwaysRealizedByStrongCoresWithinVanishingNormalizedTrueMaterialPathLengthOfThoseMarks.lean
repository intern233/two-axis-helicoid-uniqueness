import TwoAxisHelicoid.PaperAtAnyRemoteMovingMaterialMarkOneFiniteIntrinsicWindowWithAnyFixedRelativeCurvatureBoundExcludesItsLimitFromTheEntireActualSecondarySingularSet
import TwoAxisHelicoid.PaperAReachableActualLowerConcentratingSequenceCanBeMovedByVanishingRelativePathLengthToSelfControlledCurvatureCoresAtTheSameSecondaryPoint
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At a true singularity every marked sheet has higher-curvature
material in each fixed intrinsic window. The same-filter diagonal
and intrinsic point selection give controlled marks at vanishing cost. -/
theorem every_true_secondary_singularity_on_the_limit_of_remote_material_marks_admits_strong_curvature_cores_at_vanishing_normalized_true_path_length_from_the_marks_themselves
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop){a c:ℕ→ℝ}(p:ℕ→s.carrier)(o:ℕ→E3){w y:E3}(nz:w≠0)
    (ap:∀i,0<a i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(grow:Tendsto c (l:Filter ℕ) atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let Z:=fun i (u:s.carrier)=>c i • (X i u-o i)
    Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y)→
    y∈ActualSecondaryCurvatureConcentrations s a (fun i=>(c i)⁻¹) o (l:Filter ℕ)→
    ∃(r:ℕ→s.carrier)(e:ℕ→ℝ),Tendsto e (l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>Z i (r i)) (l:Filter ℕ) (𝓝 y) ∧
    Tendsto (fun i=>(c i)⁻¹*κ i (r i)) (l:Filter ℕ) atTop ∧
    (∀ᶠ i in (l:Filter ℕ),HasShortPhysicalPath (X i) (p i) (r i) (e i/c i)) ∧
    ∀K>0,∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (r i) u (K/κ i (r i))→κ i u≤2*κ i (r i) := by
  classical
  intro X κ Z pw zy hit
  let d:=fun k:ℕ=>(k:ℝ)+1
  have dp(k:ℕ):0<d k:=by dsimp only [d];positivity
  let P:=fun k i (u:s.carrier)=>HasShortPhysicalPath (X i) (p i) u ((d k)⁻¹/c i) ∧ d k*c i<κ i u
  have every(k:ℕ):∀ᶠ i in (l:Filter ℕ),∃u,P k i u:=by
    have fail:¬∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u ((d k)⁻¹/c i)→κ i u≤d k*c i:=fun bound=>a_finite_intrinsic_window_with_any_fixed_relative_curvature_bound_at_a_moving_mark_excludes_its_limit_from_the_actual_secondary_curvature_singular_set (inv_pos.mpr (dp k)) (dp k) s l p o nz ap az grow pw zy bound hit
    filter_upwards [Ultrafilter.eventually_not.mpr fail] with i miss
    push Not at miss
    exact miss
  obtain ⟨j,jg,okay⟩:=diverging_diagonal_of_eventually_each finer (fun k i=>∃u,P k i u) every
  let q:=fun i=>if h:∃u,P (j i) i u then h.choose else p i
  have event:∀ᶠ i in (l:Filter ℕ),P (j i) i (q i):=okay.mono (fun i h=>by simpa only [q,dite_eq_left h] using h.choose_spec)
  let G:=fun i=>d (j i)
  have gg:Tendsto G (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono (fun i=>(show (j i:ℝ)≤G i by dsimp only [G,d];linarith))
    exact tendsto_natCast_atTop_atTop.comp jg
  have rz:Tendsto (fun i=>(G i)⁻¹) (l:Filter ℕ) (𝓝 0):=tendsto_inv_atTop_zero.comp gg
  have almost:∀ᶠ i in (l:Filter ℕ),dist (Z i (p i)) (Z i (q i))≤(G i)⁻¹:=by
    filter_upwards [event,grow.eventually_gt_atTop 0] with i ok ci
    dsimp only [Z]
    rw [dist_smul₀,Real.norm_of_nonneg ci.le,dist_sub_right]
    have dist:=ok.1.dist_le
    rw [dist_comm] at dist
    exact (mul_le_mul_of_nonneg_left dist ci.le).trans_eq (by dsimp only [G];field_simp)
  have nearby:=zy.congr_dist (squeeze_zero' (.of_forall fun _=>dist_nonneg) almost rz)
  have tall:Tendsto (fun i=>(c i)⁻¹*κ i (q i)) (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ gg
    filter_upwards [event,grow.eventually_gt_atTop 0] with i ok ci
    rw [←div_eq_inv_mul,le_div_iff₀ ci]
    exact ok.2.le
  obtain ⟨r,e,ez,rx,rh,step,ctrl⟩:=every_actual_sequence_at_a_secondary_concentration_can_be_moved_by_vanishing_normalized_true_path_cost_to_curvature_cores_with_growing_self_control_in_the_same_frame s ap grow o q nearby tall
  let E:=fun i=>2*((G i)⁻¹+|e i|)
  have z:Tendsto E (l:Filter ℕ) (𝓝 0):=by simpa only [E,abs_zero,add_zero,mul_zero] using (rz.add ez.abs).const_mul 2
  refine ⟨r,E,z,rx,rh,?_,ctrl⟩
  filter_upwards [event,step,grow.eventually_gt_atTop 0] with i ok next ci
  have epos:=inv_nonneg.mpr (dp (j i)).le
  have h₁:(G i)⁻¹≤(G i)⁻¹+|e i|:=le_add_of_nonneg_right (abs_nonneg _)
  have h₂:e i≤(G i)⁻¹+|e i|:=(le_abs_self _).trans (le_add_of_nonneg_left epos)
  have joined:=(ok.1.mono (div_le_div_of_nonneg_right h₁ ci.le)).trans_double (next.mono (div_le_div_of_nonneg_right h₂ ci.le))
  convert joined using 1
  dsimp only [E];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_secondary_singularity_on_the_limit_of_remote_material_marks_admits_strong_curvature_cores_at_vanishing_normalized_true_path_length_from_the_marks_themselves
