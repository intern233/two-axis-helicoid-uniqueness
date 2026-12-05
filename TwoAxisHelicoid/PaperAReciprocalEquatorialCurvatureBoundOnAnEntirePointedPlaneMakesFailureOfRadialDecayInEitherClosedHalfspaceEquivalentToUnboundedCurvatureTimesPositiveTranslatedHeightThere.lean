import TwoAxisHelicoid.PaperALargeSignedHeightCurvatureProductOnTheActualPointedPlaneProducesAnOriginalSuccessorAboveThatHeightWithPrescribedOwnScaleControlAndAnExplicitMaterialPathBudget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A reciprocal curvature bound only in the equatorial cone, and a global curvature
bound, suffice to replace any antipodality condition by failure of radial decay
in the chosen closed halfspace. The favorable points have unbounded translated
height-curvature product even when the translated height threshold is positive. -/
theorem a_bounded_curvature_field_with_an_equatorial_reciprocal_bound_either_decays_radially_throughout_the_chosen_halfspace_or_has_unbounded_positive_translated_height_curvature
    {V:Type*}(F:V→E3)(k:V→ℝ)(nonneg:∀x,0≤k x)(bound:∀x,k x≤2){n:E3}{d γ:ℝ}(dp:0<d)(gp:0<γ)
    (cone:∀u:V,d<‖F u‖→|inner ℝ (F u) n|<γ*‖F u‖→γ*‖F u‖*k u≤1)
    (m:E3)(sign:m=n ∨ m= -n):
    (∃C>0,∀u:V,0≤ inner ℝ (F u) m→(1+‖F u‖)*k u≤C) ∨
      ∀H:ℝ,∀B>0,∃u:V,0≤ inner ℝ (F u) m ∧ 0<k u ∧ B<(inner ℝ (F u) m-H)*k u:=by
  classical
  by_cases radial:∃C>0,∀u:V,0≤ inner ℝ (F u) m→(1+‖F u‖)*k u≤C
  · exact Or.inl radial
  right
  intro H B bp
  by_contra! no
  let C:=2*(1+d)+2+(1+B+2*|H|)/γ
  apply radial ⟨C,by dsimp only [C];positivity,?_⟩
  intro u upper
  have positive:=nonneg u
  have cap:=bound u
  have margin:0≤(1+B+2*|H|)/γ:=by positivity
  by_cases near:‖F u‖≤d
  · have small:‖F u‖*k u≤2*d:=(mul_le_mul near cap positive dp.le).trans_eq (mul_comm _ _)
    dsimp only [C];nlinarith only [cap,small,margin]
  have sam:|inner ℝ (F u) n|=inner ℝ (F u) m:=by
    rcases sign with rfl|rfl
    · exact abs_of_nonneg upper
    · rw [inner_neg_right] at upper ⊢;exact abs_of_nonpos (by linarith)
  have upperBound:γ*‖F u‖*k u≤1+B+2*|H|:=by
    by_cases small:inner ℝ (F u) m<γ*‖F u‖
    · have c:=cone u (lt_of_not_ge near) (sam ▸ small)
      linarith only [c,bp,abs_nonneg H]
    · by_cases zero:k u=0
      · rw [zero,mul_zero];positivity
      have hno:=no u upper (lt_of_le_of_ne positive (Ne.symm zero))
      have low:=mul_le_mul_of_nonneg_right (le_of_not_gt small) positive
      have pay:H*k u≤2*|H|:=(mul_le_mul (le_abs_self H) cap positive (abs_nonneg H)).trans_eq (mul_comm _ _)
      linarith only [low,hno,pay]
  have kbound:‖F u‖*k u≤(1+B+2*|H|)/γ:=(le_div_iff₀ gp).mpr (by linarith only [upperBound,mul_assoc γ ‖F u‖ (k u),mul_comm γ (‖F u‖*k u)])
  dsimp only [C]
  nlinarith only [kbound,cap,dp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_curvature_field_with_an_equatorial_reciprocal_bound_either_decays_radially_throughout_the_chosen_halfspace_or_has_unbounded_positive_translated_height_curvature

