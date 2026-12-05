import TwoAxisHelicoid.PaperTheTrueLogarithmicMinimalGraphEquationAndCartesianSlopeBoundAreInvariantUnderVerticalSheetTranslationAndSignedAngularReflection
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function
open scoped ContDiff Topology
def cmOrientedPoint (d : Bool) (z : ℂ) := if d then z else conjCLE z
def cmOrientedHeight (d : Bool) (h : ℂ→ℝ) := if d then h else cmSignedReflect h
def cmGeometricPairDomain (d : Bool) (P : ℝ) (U : Set ℂ) :=
  cmOrientedPoint d ⁻¹' U ∩ (fun z:ℂ=>cmOrientedPoint d (z+⟨0,P⟩)) ⁻¹' U
def cmRawSeparation (P : ℝ) (h : ℂ→ℝ) (z : ℂ) := h z-h (z+⟨0,P⟩)
def cmSeparationBase (d : Bool) (P : ℝ) (z : ℂ) := if d then z else conjCLE z-⟨0,P⟩

theorem cm_oriented_actual_separation (d : Bool) (P : ℝ) (h : ℂ→ℝ) (z : ℂ) :
    cmOrientedHeight d h z-cmOrientedHeight d h (z+⟨0,P⟩) =
      cmRawSeparation P h (cmSeparationBase d P z) := by
  cases d
  · have e : conjCLE (z+⟨0,P⟩)=conjCLE z-⟨0,P⟩ := by apply Complex.ext <;> simp [sub_eq_add_neg]
    simp [cmOrientedHeight,cmSignedReflect,cmRawSeparation,cmSeparationBase,e]
    ring
  · rfl

/-- Each signed pair used by the conical-area argument is exactly one original minimal graph and its next sheet, with angular reversal used only on the negative side. -/
theorem one_actual_minimal_spatial_graph_generates_both_ordered_adjacent_logarithmic_minimal_graph_pairs_in_their_natural_open_domains
    {U : Set ℂ} {h : ℂ→ℝ} (op : IsOpen U) (g : SublinearSepMinimalGraph h U)
    (P : ℝ) (order : ∀ z∈U, z+⟨0,P⟩∈U → 0 < cmRawSeparation P h z) (d : Bool) :
    CMLogSeparationPair (cmAngularTranslate P (cmOrientedHeight d h)) (cmOrientedHeight d h) (cmGeometricPairDomain d P U) := by
  let v := cmOrientedHeight d h
  let V := cmOrientedPoint d ⁻¹' U
  have cv : Continuous (cmOrientedPoint d) := by
    cases d
    · exact conjCLE.continuous
    · exact continuous_id
  have smooth : ∀ z∈V,ContDiffAt ℝ 2 v z := by
    intro z hz
    cases d
    · exact ((g.smooth _ hz).comp z conjCLE.contDiff.contDiffAt).neg.of_le (by norm_num)
    · exact (g.smooth _ hz).of_le (by norm_num)
  have minimal : ∀ z∈V,SublinearSepLogMinimal v z := by
    intro z hz
    have raw := the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point ((g.smooth _ hz).of_le (by norm_num)) (g.minimal _ hz)
    cases d
    · exact (signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope h P z).2.1.mpr raw
    · exact raw
  have slope : ∀ z∈V, fderiv ℝ v z 1^2+fderiv ℝ v z I ^ 2 ≤ Real.exp (2*z.re)/4 := by
    intro z hz
    have raw := g.gradient _ hz
    cases d
    · change fderiv ℝ (cmSignedReflect h) z 1^2 + fderiv ℝ (cmSignedReflect h) z I ^ 2 ≤ _
      rw [(signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope h P z).2.2.2]
      exact raw
    · exact raw
  refine ⟨(op.preimage cv).inter (op.preimage (cv.comp (continuous_id.add continuous_const))),?_,fun z hz=>smooth z hz.1,?_,fun z hz=>minimal z hz.1,?_,fun z hz=>slope z hz.1,?_⟩
  · intro z hz
    exact (smooth _ hz.2).comp z (contDiffAt_id.add contDiffAt_const)
  · intro z hz
    exact (signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope v P z).1.mpr (minimal _ hz.2)
  · intro z hz
    rw [(signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope v P z).2.2.1]
    simpa using slope _ hz.2
  · intro z hz
    apply sub_pos.mp
    change 0 < cmOrientedHeight d h z-cmOrientedHeight d h (z+⟨0,P⟩)
    rw [cm_oriented_actual_separation]
    apply order
    · cases d
      · have e : conjCLE (z+⟨0,P⟩)=conjCLE z-⟨0,P⟩ := by apply Complex.ext <;> simp [sub_eq_add_neg]
        change conjCLE z - ⟨0,P⟩ ∈ U;rw [←e];exact hz.2
      · exact hz.1
    · cases d
      · simpa [cmSeparationBase,cmOrientedPoint] using hz.1
      · exact hz.2
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.one_actual_minimal_spatial_graph_generates_both_ordered_adjacent_logarithmic_minimal_graph_pairs_in_their_natural_open_domains
