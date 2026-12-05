import TwoAxisHelicoid.PaperEveryMaterialSheetInAnArbitraryFixedBlowupWindowHasUniformShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- Every point of the original surface in a prescribed multiple of
the curvature-length ball of a controlled center is on its physical
short-path component. This conclusion includes points on arbitrary sheets. -/
theorem all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths
    (T:ℝ)(tp:0<T):
    ∃C J:ℝ,0<C ∧ 0<J ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀p:s.carrier,
      let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
      let Y:=fun w:s.carrier=>a • s.position w
      let κ:=surfaceCurvatureScale Y
      let c:=κ p
      0<c → a*B+J/c≤‖X p‖ →
      (∀w:s.carrier,HasShortPhysicalPath X p w ((C+1)/c) → κ w≤2*c) →
      ∀w:s.carrier,dist (X w) (X p)<T/c → HasShortPhysicalPath X p w (C/c) ∧ κ w≤2*c:=by
  obtain ⟨C,J,cp,jp,all⟩:=all_original_samples_in_any_fixed_normalized_curvature_window_have_uniform_short_paths T tp
  refine ⟨C,J,cp,jp,?_⟩
  intro s
  obtain ⟨B,bp,build⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a ap p X Y κ c pos far control w near
  let b:=c*a
  have bpos:0<b:=mul_pos pos ap
  let Z:=fun v:s.carrier=>b • coordinateToEuclidean (s.position v)
  let F:=fun v:s.carrier=>b • s.position v
  have z(v:s.carrier):Z v=c • X v:=by dsimp [Z,X,b];rw [smul_smul]
  have scale(u v:s.carrier):dist (Z u) (Z v)=c*dist (X u) (X v):=by rw [z,z,dist_smul₀,Real.norm_of_nonneg pos.le]
  have back(u v:s.carrier):dist (X u) (X v)=c⁻¹*dist (Z u) (Z v):=by rw [scale,←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  have inverse{u v:s.carrier}{d:ℝ}(path:HasShortPhysicalPath Z u v d):HasShortPhysicalPath X u v (d/c):=by
    simpa only [div_eq_inv_mul] using path.of_dist_scale (inv_pos.mpr pos) back
  have cur(v:s.carrier):surfaceCurvatureScale F v=κ v/c:=by
    have big:=positive_surface_dilation_curvature s.regular_charts s.minimal bpos 0 v
    have little:=positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 v
    simp only [sub_zero] at big little
    change surfaceCurvatureScale F v=surfaceCurvatureScale Y v/c
    rw [show surfaceCurvatureScale F v=surfaceCurvatureScale s.position v/b from big,
      show surfaceCurvatureScale Y v=surfaceCurvatureScale s.position v/a from little,div_div,mul_comm a c]
  have room:b*B+J≤‖Z p‖:=by
    rw [z,norm_smul,Real.norm_of_nonneg pos.le]
    have h:=mul_le_mul_of_nonneg_left far pos.le
    rw [mul_add,mul_div_cancel₀ _ pos.ne'] at h
    simpa only [b,mul_assoc] using h
  have init:1≤ surfaceCurvatureScale F p:=by rw [cur,show κ p=c from rfl,div_self pos.ne']
  have cap(u:s.carrier)(path:HasShortPhysicalPath Z p u (C+1)):surfaceCurvatureScale F u≤2:=by
    rw [cur,div_le_iff₀ pos];exact control u (inverse path)
  have close:dist (Z w) (Z p)<T:=by rw [scale,mul_comm];exact (lt_div_iff₀ pos).mp near
  obtain ⟨short,bound⟩:=build b bpos p room init cap w close
  refine ⟨inverse short,?_⟩
  change surfaceCurvatureScale F w≤2 at bound
  rw [cur,div_le_iff₀ pos] at bound
  exact bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths

