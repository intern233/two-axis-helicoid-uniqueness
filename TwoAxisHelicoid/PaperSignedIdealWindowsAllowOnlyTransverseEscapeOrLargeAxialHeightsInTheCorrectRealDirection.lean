import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Complex
open scoped Topology
/-- In a wrong-sign sublevel the transverse holomorphic coordinate must
itself escape. Conversely, bounded transverse windows force the true
complex height to escape inside every narrow cone around the correct
real ray. The results hold for entire marked neighborhoods. -/
theorem signed_control_and_a_jointly_proper_pair_give_uniform_transverse_escape_and_axial_sector_limits
    {Q:Type*}(d:Q→ℝ)(H G:Q→ℂ)(s:ℝ)(src:Set Q)(near:Q→ℝ)
    (joint:∀q∈src,d q≤4*(|(H q).re| + ‖G q‖))
    (sign:s=1 ∨ s= -1)
    (weak:∀ε>0,∃δ>0,∃D:ℝ,∀q∈src,D≤d q → near q<δ → -(ε*d q)≤s*(H q).re)
    (imaginary:∀ε>0,∃D:ℝ,∀q∈src,D≤d q → |(H q).im|≤ε*d q):
    (∀B:ℝ,∀L:ℝ,∃δ>0,∃D:ℝ,∀q∈src,D≤d q → near q<δ → s*(H q).re≤L →
      B<‖G q‖ ∧ d q≤8*‖G q‖) ∧
    ∀η>0,∀B:ℝ,∀L:ℝ,∃δ>0,∃D:ℝ,∀q∈src,D≤d q → near q<δ → ‖G q‖≤B →
      L<s*(H q).re ∧ d q≤8*(s*(H q).re) ∧ |(H q).im|≤η*(s*(H q).re):=by
  obtain ⟨δ,dp,d₀,wk⟩:=weak (1/16) (by norm_num)
  have mag(q:Q):|s*(H q).re|=|(H q).re|:=by rcases sign with rfl|rfl <;> simp
  constructor
  · intro B L
    refine ⟨δ,dp,max d₀ (max (16*L+1) (8*B+1)),?_⟩
    intro q hq df ne low
    have w:=wk q hq ((le_max_left _ _).trans df) ne
    have threshold:16*L+1≤d q:=(le_max_left _ _).trans ((le_max_right _ _).trans df)
    have speed:8*B+1≤d q:=(le_max_right _ _).trans ((le_max_right _ _).trans df)
    have bh:|(H q).re|≤d q/16:=by
      rw [←mag,abs_le];constructor <;> linarith
    have j:=joint q hq
    constructor <;> linarith
  · intro η hp B L
    obtain ⟨d₁,im⟩:=imaginary (η/8) (by positivity)
    refine ⟨δ,dp,max (max d₀ d₁) (max (8*B+1) (8*L+1)),?_⟩
    intro q hq df ne small
    have w:=wk q hq ((le_max_left _ _).trans ((le_max_left _ _).trans df)) ne
    have ii:=im q hq ((le_max_right _ _).trans ((le_max_left _ _).trans df))
    have e:8*B+1≤d q:=(le_max_left _ _).trans ((le_max_right _ _).trans df)
    have k:8*L+1≤d q:=(le_max_right _ _).trans ((le_max_right _ _).trans df)
    have j:=joint q hq
    rw [←mag] at j
    by_cases positive:0≤s*(H q).re
    · rw [abs_of_nonneg positive] at j
      have hi:d q≤8*(s*(H q).re):=by linarith
      exact ⟨by linarith,hi,by nlinarith only [ii,mul_le_mul_of_nonneg_left hi hp.le]⟩
    · rw [abs_of_neg (lt_of_not_ge positive)] at j
      exfalso;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.signed_control_and_a_jointly_proper_pair_give_uniform_transverse_escape_and_axial_sector_limits
