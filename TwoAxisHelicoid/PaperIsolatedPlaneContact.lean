import TwoAxisHelicoid.PaperPuncturedMinimalHeightPrinciple

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A relatively closed punctured minimal surface in the open side of a
supporting plane cannot have the puncture as its sole contact with that plane.
Only the part in the closed unit ball and interior local plaques are used. -/
theorem origin_not_in_closure_of_punctured_positive_minimal_set (F:Set E3) (T:E3→L[ℝ]ℝ)
    (closed:IsClosed (insert 0 (F ∩ closedBall 0 1)))
    (positive:∀ q∈F,q≠0 → ‖q‖≤1 → 0<T q)
    (plaque:∀ q∈F,q≠0 → ‖q‖<1 →
      ∃ X:ℂ→E3,X 0=q ∧ (∀ᶠ z in 𝓝 0,X z∈F) ∧ HarmonicAt X 0 ∧
        (⟪fderiv ℝ X 0 1,fderiv ℝ X 0 I⟫=0 ∧ ‖fderiv ℝ X 0 1‖=‖fderiv ℝ X 0 I‖) ∧
        Injective (fderiv ℝ X 0)) :
    (0:E3) ∉ closure (F \ {0}) := by
  let S:=fun q:E3=>‖q‖^2
  have sc:Continuous S:=continuous_norm.pow 2
  have bound {q:E3} (hq:S q≤1):‖q‖≤1:=by
    change ‖q‖^2≤1 at hq
    nlinarith [norm_nonneg q]
  have compact (r:ℝ) (rp:0<r):IsCompact {q:E3|q∈F ∧ r≤S q ∧ S q≤1}:=by
    let A:=insert 0 (F ∩ closedBall 0 1)
    have e:{q:E3|q∈F ∧ r≤S q ∧ S q≤1}=A ∩ (S ⁻¹' Icc r 1):=by
      ext q
      constructor
      · rintro ⟨yf,yl,yr⟩
        exact ⟨Or.inr ⟨yf,mem_closedBall_zero_iff.mpr (bound yr)⟩,yl,yr⟩
      · rintro ⟨hq,yl,yr⟩
        rcases hq with h|⟨yf,_⟩
        · subst q; simp [S] at yl; linarith
        · exact ⟨yf,yl,yr⟩
    apply (isCompact_closedBall (0:E3) 1).of_isClosed_subset
    · rw [e]; exact closed.inter (isClosed_Icc.preimage sc)
    · exact fun q hq=>mem_closedBall_zero_iff.mpr (bound hq.2.2)
  let E:Set E3:={q|q∈F ∧ 1≤S q ∧ S q≤1}
  have boundary:∃ b:ℝ,0<b ∧ ∀ q∈F,S q=1 → b≤T q:=by
    by_cases he:E.Nonempty
    · obtain ⟨p,hp,least⟩:=(compact 1 one_pos).exists_isMinOn he T.continuous.continuousOn
      have ne:p≠0:=by rintro rfl; have:=hp.2.1; norm_num [S] at this
      exact ⟨T p,positive p hp.1 ne (bound hp.2.2),fun q qf eq=>least ⟨qf,eq.ge,eq.le⟩⟩
    · exact ⟨1,one_pos,fun q qf eq=>False.elim (he ⟨q,qf,eq.ge,eq.le⟩)⟩
  obtain ⟨b,bp,bd⟩:=boundary
  have minH:=punctured_minimal_height_minimum F T (R:=1) (L:=0) compact
    (fun q qf qne qr=>(positive q qf qne (bound qr)).le) bd
    (fun q qf qne qr=>plaque q qf qne (by nlinarith [norm_nonneg q]))
  intro acc
  let U: Set E3:={q|T q<b ∧ S q<1}
  have op:IsOpen U:=(isOpen_lt T.continuous continuous_const).inter (isOpen_lt sc continuous_const)
  have mem:(0:E3)∈U:=⟨by simpa using bp,by simp [S]⟩
  obtain ⟨y,hy,hf⟩:=mem_closure_iff.mp acc U op mem
  exact (not_lt_of_ge (minH y hf.1 hf.2 hy.2.le)) hy.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.origin_not_in_closure_of_punctured_positive_minimal_set

