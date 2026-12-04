import TwoAxisHelicoid.PaperSpinBeltramiScaleChoice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff ComplexConjugate
private theorem spinScaledHomeomorph_derivative (a : SpinSmallBeltrami) (z : ℂ) :
    HasFDerivAt (spinSmallBeltramiHomeomorph a)
      (spinWirtingerLinear (spinPlaneBeltramiDz a.1 z) (spinPlaneSynthesis a.1 z * spinPlaneBeltramiDz a.1 z)) z :=
  spinPlaneBeltramiCoordinate_hasFDerivAt (spinSmallBeltrami_norm_lt_one a) z

attribute [local irreducible] spinSmallBeltramiHomeomorph spinPlaneBeltramiDz spinPlaneSynthesis

def spinFamilyAtSmallCoefficient (μ : ℝ × ℂ → ℂ) (p : ℝ) (a : ℝ → SpinWienerSeries)
    (ha : Continuous a) (hp : ‖a p‖ < (1:ℝ)/8) (disk : Set ℂ) (hd : IsOpen disk) (h0 : 0∈disk)
    (hμ : ∀ t z, z∈disk → spinPlaneSynthesis (a t) z = μ (t,z)) : SpinLocalBeltramiFamily μ p where
  time := spinSmallFamilyTime a
  time_open := isOpen_lt ha.norm continuous_const
  center := hp
  disk := disk
  disk_open := hd
  origin := h0
  chart t := spinSmallBeltramiHomeomorph (spinSmallFamilyParameter a t)
  dz t := spinPlaneBeltramiDz (a t.1)
  dz_ne t := spinSmallBeltramiDz_ne (spinSmallFamilyParameter a t)
  chart_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => spinSmallBeltramiHomeomorph v.1 v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiHomeomorph_joint (spinSmallFamilyPair_continuous ha)
  inv_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => (spinSmallBeltramiHomeomorph v.1).symm v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiHomeomorph_inverse_joint (spinSmallFamilyPair_continuous ha)
  dz_joint := by
    change Continuous ((fun v : SpinSmallBeltrami × ℂ => spinPlaneBeltramiDz v.1.1 v.2) ∘ spinSmallFamilyPair a)
    exact Continuous.comp (f:=spinSmallFamilyPair a) spinSmallBeltramiDz_joint (spinSmallFamilyPair_continuous ha)
  beltrami t z hz := by
    exact (hμ t.1 z hz) ▸ (spinScaledHomeomorph_derivative (spinSmallFamilyParameter a t) z)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFamilyAtSmallCoefficient
