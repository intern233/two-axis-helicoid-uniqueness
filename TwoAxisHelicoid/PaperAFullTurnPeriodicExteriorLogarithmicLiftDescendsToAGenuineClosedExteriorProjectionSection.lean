import TwoAxisHelicoid.PaperEveryWholeExteriorLogarithmicSingleLeafSheetHasAUniformStrictTurnOrderOrIsExactlyPeriodic
import Mathlib.Analysis.Complex.CoveringMap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric
open scoped Topology

/-- Actual full-turn periodicity descends the given continuous logarithmic
lift to one single-valued section on the entire closed projected exterior. -/
theorem an_entire_outward_logarithmic_lift_fixed_by_one_full_turn_gives_a_continuous_closed_exterior_section
    {M:Type*}[TopologicalSpace M](P:M→ℂ){b:ℂ}(bn:b≠0)
    (G:C({z:ℂ|0≤z.re},M))(proj:∀z,P (G z)=Complex.exp z.val*b)
    (per:∀z,G (exteriorLogarithmicPositiveTurn z)=G z):
    ∃f:C({w:ℂ|‖b‖≤‖w‖},M),(∀w,P (f w)=w.val) ∧ range f⊆range G := by
  let D:={z:ℂ|0≤z.re}
  let τ:ℂ:=2*(Real.pi:ℂ)*Complex.I
  have tre:τ.re=0:=by dsimp [τ];rw [Complex.mul_I_re];norm_num
  let clip(z:ℂ):D:=⟨z+((max 0 (-z.re):ℝ):ℂ),by
    change 0≤(z+((max 0 (-z.re):ℝ):ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re];linarith [le_max_right (0:ℝ) (-z.re)]⟩
  have cid(z:ℂ)(zz:0≤z.re):(clip z).val=z:=by
    change z+((max 0 (-z.re):ℝ):ℂ)=z
    rw [max_eq_left (neg_nonpos.mpr zz),Complex.ofReal_zero,add_zero]
  have cc:Continuous clip:=by
    apply Continuous.subtype_mk
    exact continuous_id.add (Complex.continuous_ofReal.comp (continuous_const.max Complex.continuous_re.neg))
  let g:ℂ→M:=G ∘ clip
  have periodic:Function.Periodic g τ:=by
    intro z
    exact (congrArg G (show clip (z+τ)=exteriorLogarithmicPositiveTurn (clip z) from Subtype.ext (by
      change (z+τ)+((max 0 (-(z+τ).re):ℝ):ℂ)=(z+((max 0 (-z.re):ℝ):ℂ))+τ
      rw [Complex.add_re,tre,add_zero];abel))).trans (per _)
  let E:={z:ℂ|z≠0}
  let q:ℂ→E:=fun z=>⟨Complex.exp z,Complex.exp_ne_zero _⟩
  let j:E→M:=fun w=>g (Complex.log w.val)
  have eq(z:ℂ):j (q z)=g z:=by
    obtain ⟨k,hk⟩:=Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
    change g (Complex.log (Complex.exp z))=g z
    rw [hk]
    exact periodic.int_mul k z
  have qc:Continuous q:=Complex.continuous_exp.subtype_mk _
  have qe:Surjective q:=fun w=>⟨Complex.log w.val,Subtype.ext (Complex.exp_log w.property)⟩
  have qo:IsOpenMap q:=(show IsOpen E from isClosed_singleton.isOpen_compl).isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr Complex.isOpenMap_exp
  have jc:Continuous j:=(qo.isQuotientMap qc qe).continuous_iff.mpr (by
    rw [show j ∘ q=g from funext eq]
    exact G.continuous.comp cc)
  let W:={w:ℂ|‖b‖≤‖w‖}
  have wn(w:W):w.val≠0:=norm_pos_iff.mp ((norm_pos_iff.mpr bn).trans_le w.2)
  let u(w:W):E:=⟨w.val/b,div_ne_zero (wn w) bn⟩
  let f:C(W,M):=⟨j ∘ u,jc.comp ((continuous_subtype_val.div_const _).subtype_mk _)⟩
  refine ⟨f,?_,?_⟩
  · intro w
    have pos:0≤(Complex.log (w.val/b)).re:=by
      rw [Complex.log_re,norm_div]
      exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr bn)).mpr w.2)
    change P (G (clip (Complex.log (w.val/b))))=w.val
    rw [proj,cid _ pos,Complex.exp_log (div_ne_zero (wn _) bn),div_mul_cancel₀ _ bn]
  · rintro _ ⟨w,rfl⟩
    exact ⟨clip (Complex.log (w.val/b)),rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_outward_logarithmic_lift_fixed_by_one_full_turn_gives_a_continuous_closed_exterior_section
