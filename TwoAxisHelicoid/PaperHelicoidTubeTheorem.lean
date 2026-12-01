import TwoAxisHelicoid.PaperTubeProjection
import TwoAxisHelicoid.PaperTubeHessianOperator
import TwoAxisHelicoid.PaperHelicoidShapeOperator
import TwoAxisHelicoid.PaperSignedPitchTube

/-! The three literal parts of final-paper Definition-Lemma 4.1.
All distance, derivative and operator norms are the genuine Euclidean ones. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric InnerProductSpace
open scoped ContDiff RealInnerProductSpace

theorem paper_deflem_4_1_part1 :
    paperUnitTube.source={q | |q.2|<1} ∧
    paperUnitTube.target={x | infDist x (helicoidSurface 1)<1} ∧
    (∀ q,paperUnitTube q=helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1) ∧
    ContDiff ℝ ∞ paperUnitTube ∧
    (∀ x∈paperUnitTube.target,ContDiffAt ℝ ∞ paperUnitTube.symm x) ∧
    ∀ q : (ℝ × ℝ) × ℝ,|q.2|<1 →
      infDist (helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1) (helicoidSurface 1)=|q.2| :=
  ⟨rfl,rfl,paperUnitTubeMap_eq_normal,paperUnitTubeMap_contDiff,
    fun _ hx => paperUnitTubeInverse_contDiffAt hx,fun _ hq => paperUnitTube_infDist hq⟩

theorem paper_deflem_4_1_part2 :
    (∀ x∈paperUnitTube.target,
      paperUnitTube.symm x=(paperTubeProjection x,paperSignedDistance x) ∧
      (∀ y∈helicoidSurface 1,dist x y=infDist x (helicoidSurface 1) ↔
        y=helicoidMap 1 (paperTubeProjection x)) ∧
      gradient paperSignedDistance x=helicoidNormal 1 (paperTubeProjection x) ∧
      (∀ v : E3,fderiv ℝ paperTubeProjection x v=0 ↔
        ∃ c : ℝ,v=c • helicoidNormal 1 (paperTubeProjection x)) ∧
      ‖fderiv ℝ (gradient paperSignedDistance) x‖≤1/(1-|paperSignedDistance x|)) ∧
    ∀ b : ℝ × ℝ,‖helicoidActualShapeOperator b‖=1/(helicoidQ b.1)^2 ∧
      ‖helicoidActualShapeOperator b‖≤1 := by
  constructor
  · intro x hx
    refine ⟨rfl,?_,?_,?_,paperSignedDistance_gradient_opNorm hx⟩
    · intro y hy
      constructor
      · exact paperTubeProjection_unique_nearest hx hy
      · rintro rfl
        exact paperTubeProjection_nearest hx
    · rw [paperSignedDistance_gradient hx,paperTubeNormal_eq_projection]
    · intro v
      rw [paperTubeProjection_kernel_iff hx,paperTubeNormal_eq_projection]
  · intro b
    exact ⟨helicoidActualShapeOperator_opNorm b,helicoidActualShapeOperator_bound b⟩

theorem paper_deflem_4_1_part3 {p : ℝ} (hp : p≠0) :
    ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) E3,
      e.source={q | |q.2|< |p|} ∧
      e.target={x | infDist x (helicoidSurface p)< |p|} ∧
      (∀ q,e q=helicoidMap p q.1+q.2 • helicoidNormal p q.1) ∧
      ContDiff ℝ ∞ e ∧ (∀ x∈e.target,ContDiffAt ℝ ∞ e.symm x) ∧
      ∀ q : (ℝ × ℝ) × ℝ,|q.2|< |p| →
        infDist (helicoidMap p q.1+q.2 • helicoidNormal p q.1) (helicoidSurface p)=|q.2| :=
  paper_signed_pitch_normal_tube hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_deflem_4_1_part1
#print axioms TwoAxisHelicoid.Paper.paper_deflem_4_1_part2
#print axioms TwoAxisHelicoid.Paper.paper_deflem_4_1_part3
