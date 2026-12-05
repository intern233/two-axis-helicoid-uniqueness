import TwoAxisHelicoid.PaperFullFlatRawLevelsGiveUniformTwoAxisFlatteningInEveryOffAxisCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In any fixed region of complex-height values separated angularly
from the two infinite real rays (including an arbitrary bounded
horizontal strip), the original surface flattens uniformly at infinity.
The only scalar input is the true companion's sublinear growth. -/
theorem sublinear_companion_forces_uniform_flattening_on_every_transverse_complex_height_window
    {P:Type*}(X N:P→E3)(V A:P→ℝ)(m:E3)(unit:‖m‖=1)
    (sublinear:∀ε>0,∃R>0,∀p:P,R≤‖X p‖→|V p|<ε*‖X p‖)
    (offAxis:∀κ>0,∀ε>0,∃R>0,∀p:P,R≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→
      ‖X p‖*A p<ε ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε)):
    ∀C:ℝ,∀ε>0,∃R>0,∀p:P,R≤‖X p‖→|inner ℝ (X p) m|≤C*(1+|V p|)→
      ‖X p‖*A p<ε ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε):=by
  intro C ε ep
  let B:=1+|C|
  have bp:0<B:=by dsimp [B];positivity
  have cb:C≤B:=by dsimp [B];linarith [le_abs_self C]
  obtain ⟨r,rp,small⟩:=sublinear (8*B)⁻¹ (by positivity)
  obtain ⟨s,_,flat⟩:=offAxis (1/2) (by norm_num) ε ep
  refine ⟨max r (max s (8*B)),rp.trans_le (le_max_left _ _),?_⟩
  intro p far win
  let Z:=X p
  let ρ:=‖Z‖
  have rρ:r≤ρ:=(le_max_left _ _).trans far
  have sρ:s≤ρ:=(le_max_left _ _).trans ((le_max_right _ _).trans far)
  have bρ:8*B≤ρ:=(le_max_right _ _).trans ((le_max_right _ _).trans far)
  have ρp:0<ρ:=rp.trans_le rρ
  have v:|V p|<ρ/(8*B):=by simpa only [div_eq_inv_mul] using small p rρ
  have cv:8*B*|V p|<ρ:=by linarith only [(lt_div_iff₀ (show 0<8*B by positivity)).mp v]
  have wh:|inner ℝ Z m|≤B*(1+|V p|):=win.trans (mul_le_mul_of_nonneg_right cb (by positivity))
  have narrow:|inner ℝ Z m|≤ρ/2:=by nlinarith only [wh,cv,bρ,ρp.le]
  let n:=ρ⁻¹ • Z
  have nn:‖n‖=1:=by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ρp).le];exact inv_mul_cancel₀ ρp.ne'
  let v₀:=inner ℝ n m • m
  have proj:‖v₀‖≤1/2:=by
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs,show inner ℝ n m=ρ⁻¹*inner ℝ Z m from real_inner_smul_left _ _ _,abs_mul,abs_of_pos (inv_pos.mpr ρp),←div_eq_inv_mul]
    exact (div_le_iff₀ ρp).mpr (by linarith)
  have tri:‖n‖≤‖n-v₀‖+‖v₀‖:=by simpa only [sub_add_cancel] using norm_add_le (n-v₀) v₀
  apply flat p sρ
  change 1/2≤‖n-v₀‖
  linarith only [tri,proj,nn]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sublinear_companion_forces_uniform_flattening_on_every_transverse_complex_height_window
