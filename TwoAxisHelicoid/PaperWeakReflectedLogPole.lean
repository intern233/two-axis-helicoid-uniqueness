import TwoAxisHelicoid.PaperWeakSignRectangle
import TwoAxisHelicoid.PaperHalfDiskSignPole
import TwoAxisHelicoid.AlignedEndDoublePoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- An odd real part which is only bounded on the wrong side, even by a
large constant, gives the same exact logarithmic pole as strict signs. -/
theorem log_simple_pole_of_bounded_wrong_side {F : ℂ → ℂ} {R c B : ℝ}
    (rp : 0<R) (cn : c≠0) (bp : 0≤B)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z)
    (symm : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → (F (conj z)).re= -(F z).re)
    (sign : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → -B≤c*(F z).re)
    (high : ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K<(F z).re) :
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv F) 0 ∧ meromorphicOrderAt (deriv F) 0 = ((-2:ℤ):WithTop ℤ) := by
  let a := I*(c:ℂ)
  have an : a≠0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr cn)
  let G := fun z => a*F z
  have im (z : ℂ) : (G z).im=c*(F z).re := by simp [G,a,Complex.mul_im,Complex.mul_re]
  let V := {z : ℂ | 0<‖z‖ ∧ ‖z‖<R}
  have op : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have analytic (z : ℂ) (nz : 0<‖z‖) (sz : ‖z‖<R) : AnalyticAt ℂ G z :=
    DifferentiableOn.analyticAt (s := V)
      (fun w hw => ((hol w hw.1 hw.2).const_mul a).differentiableWithinAt) (op.mem_nhds ⟨nz,sz⟩)
  have line (z : ℂ) (nz : 0<‖z‖) (sz : ‖z‖<R) (flat : z.im=0) : (G z).im=0 := by
    have fix : conj z=z := by apply Complex.ext <;> simp [flat]
    have h := symm z nz sz
    rw [fix] at h
    rw [im, show (F z).re=0 by linarith,mul_zero]
  obtain ⟨r,K,sp,sr,_,upper⟩ := positive_upper_after_linear_correction rp bp analytic line
    (fun z p s side => (im z).symm ▸ sign z p s side)
  let J := fun z => G z+(K:ℂ)*z
  have jim (z : ℂ) : (J z).im=(G z).im+K*z.im := by simp [J,Complex.mul_im]
  have unbound (k : ℝ) : ∃ᶠ z in 𝓝[≠] (0:ℂ), k<‖J z‖ := by
    have big := high ((k+‖(K:ℂ)‖+1)/‖a‖)
    apply (big.and_eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) zero_lt_one))).mono
    intro z data
    have bg := (div_lt_iff₀ (norm_pos_iff.mpr an)).mp (data.1.trans_le (Complex.re_le_norm _))
    have z1 : ‖z‖≤1 := (mem_ball_zero_iff.mp data.2).le
    have ksmall : ‖(K:ℂ)*z‖≤‖(K:ℂ)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) z1
    have tr := norm_sub_le (J z) ((K:ℂ)*z)
    rw [show J z-(K:ℂ)*z=G z by simp [J],show ‖G z‖=‖a‖*‖F z‖ by simp [G]] at tr
    linarith
  obtain ⟨mj,oj⟩ := simple_pole_of_half_disk_signs (H:=J) sp
    (fun z nz sz => (analytic z nz (sz.trans sr)).differentiableAt.add (differentiableAt_id.const_mul (K:ℂ)))
    (fun t nz sz => by
      rw [jim,Complex.ofReal_im,mul_zero,add_zero]
      exact line _ (by simpa only [Complex.norm_real,Real.norm_eq_abs] using nz)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs] using sz.trans sr) (ofReal_im _))
    (fun z _ sz side => (upper z sz side).trans_eq (jim z).symm)
    (fun z nz sz side => by
      have h := upper (conj z) (by simpa using sz) (by simpa using side)
      rw [im,symm z nz (sz.trans sr),conj_im] at h
      rw [jim,im]
      linarith) unbound
  let L := fun z : ℂ => -(K:ℂ)*z
  have al : AnalyticAt ℂ L 0 := analyticAt_const.mul analyticAt_id
  have eqG : G=J+L := by funext z; change G z=G z+(K:ℂ)*z+(-(K:ℂ))*z; ring
  have mg : MeromorphicAt G 0 := eqG ▸ mj.add al.meromorphicAt
  have og : meromorphicOrderAt G 0=((-1:ℤ):WithTop ℤ) := by
    rw [eqG,meromorphicOrderAt_add_eq_left_of_lt al.meromorphicAt _]
    · exact oj
    · rw [oj]
      exact (WithTop.coe_lt_coe.mpr (by decide : (-1:ℤ)<0)).trans_le al.meromorphicOrderAt_nonneg
  have eq : F=(fun _ : ℂ => a⁻¹)*G := by funext z; simp [G,an]
  have mc := MeromorphicAt.const a⁻¹ (0:ℂ)
  have mf : MeromorphicAt F 0 := eq ▸ mc.mul mg
  have of' : meromorphicOrderAt F 0=((-1:ℤ):WithTop ℤ) := by
    rw [eq,meromorphicOrderAt_mul mc mg,og,meromorphicOrderAt_const]
    simp [an]
  exact ⟨mf,of',mf.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n:=(-1:ℤ)) (by norm_num) of'⟩

end TwoAxisHelicoid.Paper
