import TwoAxisHelicoid.PaperGivenRhombicCoordinates
import TwoAxisHelicoid.HarmonicHeightUnique

/-! Reversing the given marking reverses the actual height coefficient
and its unique real scale; the normal field is unchanged. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

theorem scalarComplexCoefficient_comp_neg {F : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ F (-z)) :
    scalarComplexCoefficient (fun w=>F (-w)) z= -scalarComplexCoefficient F (-z) := by
  have hd:=(diff.hasFDerivAt.comp z (hasFDerivAt_id z).neg).fderiv
  change fderiv ℝ (fun w=>F (-w)) z=(fderiv ℝ F (-z)).comp (-ContinuousLinearMap.id ℝ ℂ) at hd
  unfold scalarComplexCoefficient
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]
  push_cast
  ring

theorem paper_marked_cover_negative {M : Set E3} {L : PeriodPair}
    (J : OnePoint M ≃ₜ PeriodTorus L) :
    paperMarkedCover (J.trans (Homeomorph.neg (PeriodTorus L)))=fun z=>paperMarkedCover J (-z) := by
  funext z
  rfl

theorem paper_height_negative_marking {M : Set E3} {t : ℝ} (ht : 0<t)
    (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) (paperMarkedCover J))
    {c : ℝ} (form : NormalizedHeightCoefficient ht (fun z=>immersionComplexCoefficient (paperMarkedCover J) z 2) c) :
    NormalizedHeightCoefficient ht
      (fun z=>immersionComplexCoefficient (paperMarkedCover (J.trans (Homeomorph.neg _))) z 2) (-c) := by
  refine ⟨neg_ne_zero.mpr form.1,?_⟩
  intro z hz
  have hn : -z∉(rhombicPeriodPair t ht).lattice:=by simpa using hz
  rw [paper_marked_cover_negative]
  change scalarComplexCoefficient (fun w=>paperMarkedCover J (-w) 2) z=_
  rw [scalarComplexCoefficient_comp_neg ((hX.harmonic (-z) hn 2).1.differentiableAt two_ne_zero)]
  change -immersionComplexCoefficient (paperMarkedCover J) (-z) 2=_
  have formneg:=form.2 (-z) hn
  dsimp only at formneg
  rw [formneg,(rhombicPeriodPair t ht).weierstrassP_neg]
  push_cast
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_height_negative_marking
