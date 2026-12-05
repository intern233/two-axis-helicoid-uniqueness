import TwoAxisHelicoid.PaperUniformPhysicalChordsForAllTranslatedRegularLimitDisksAtOneFixedRenormalizationOfTheTrueMaterialWindowOnTheSameUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The constants depend just on the radius and curvature cap of the
physical window, uniformly in the center sequence, surface and filter. -/
theorem one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks :
    ∃δ>0,δ<1/4096 ∧ ∀R>0,∀B:ℝ,∃μ>0,∀(s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ),
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    ∀{c:Fin 3→ℝ},Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀z:s.carrier,dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R → surfaceCurvatureScale (Y i) z≤B) →
    ∃Q:CenteredOriginalLimitDisk s q b l,Q.radius=1/4096 ∧ Q.position 0=c ∧
      (∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
        μ⁻¹*(dist u v/4)≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
        dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤μ⁻¹*(20*dist u v)) ∧
      ∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=p i ∧ InjOn (Q.parameter i) (ball 0 Q.radius) ∧
        ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
          μ⁻¹*(dist u v/4)≤dist (coordinateToEuclidean (Y i (Q.parameter i u))) (coordinateToEuclidean (Y i (Q.parameter i v))) ∧
          dist (coordinateToEuclidean (Y i (Q.parameter i u))) (coordinateToEuclidean (Y i (Q.parameter i v)))≤μ⁻¹*(20*dist u v) := by
  obtain ⟨δ,dp,dr,all⟩:=every_regular_moving_material_mark_in_one_fixed_normalization_has_a_centered_original_limit_disk_with_the_same_physical_chord_radius_and_constants
  refine ⟨δ,dp,dr,?_⟩
  intro R rp B
  let μ:=max (2/R) (max 1 B)
  have mp:0<μ:=(div_pos (by norm_num) rp).trans_le (le_max_left _ _)
  have cap:B≤μ:=(le_max_right _ _).trans (le_max_right _ _)
  have room:2≤μ*R:=(div_le_iff₀ rp).mp (le_max_left _ _)
  refine ⟨μ,mp,?_⟩
  intro s l q p b Y c cv bounds
  apply all s l q p b μ mp cv
  filter_upwards [bounds] with i ⟨bp,good⟩
  refine ⟨bp,?_⟩
  intro z inside
  let W:=centeredCurvatureDilation s.position (p i) (μ*b i)
  have rep:W z=μ • (Y i z-Y i (p i)):=by
    dsimp only [W,Y,centeredCurvatureDilation]
    rw [←smul_sub,sub_sub_sub_cancel_right,smul_smul]
  change ‖coordinateToEuclidean (W z)‖≤1 at inside
  rw [rep,map_smul,map_sub,norm_smul,Real.norm_of_nonneg mp.le,←dist_eq_norm] at inside
  have near:dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R:=by
    apply (mul_lt_mul_iff_right₀ mp).mp
    linarith only [room,inside]
  have old:=good z near
  change surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) z≤B at old
  rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) z bp] at old
  rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) z (mul_pos mp bp)]
  apply (div_le_iff₀ (mul_pos mp bp)).mpr
  calc
    surfaceCurvatureScale s.position z ≤ B*b i := (div_le_iff₀ bp).mp old
    _ ≤ μ*b i := mul_le_mul_of_nonneg_right cap bp.le
    _ ≤ 2*(μ*b i) := by linarith only [mul_pos mp bp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
