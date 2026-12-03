import TwoAxisHelicoid.PaperPickSimplePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- Odd reflection of Re F and a strict sign on just one half of a genuine
puncture force an unbounded holomorphic logarithm to have a simple pole.
The sign convention can be reversed. -/
theorem log_simple_pole_of_one_side_sign {F : ℂ → ℂ} {R c : ℝ} (rp : 0<R) (cn : c≠0)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z)
    (symm : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → (F (conj z)).re= -(F z).re)
    (sign : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0 < c*(F z).re)
    (high : ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K<(F z).re) :
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv F) 0 ∧ meromorphicOrderAt (deriv F) 0 = ((-2:ℤ):WithTop ℤ) := by
  let a := I*(c:ℂ)
  have an : a≠0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr cn)
  let G := fun z => a * F z
  have im (z : ℂ) : (G z).im=c*(F z).re := by simp [G,a,Complex.mul_im,Complex.mul_re]
  have upper (z : ℂ) (nz : 0<‖z‖) (sm : ‖z‖<R) (zp : 0<z.im) : 0<(G z).im := im z ▸ sign z nz sm zp
  have realp (z : ℂ) (nz : 0<‖z‖) (sm : ‖z‖<R) : (G z).im=0 ↔ z.im=0 := by
    have ref := symm z nz sm
    constructor
    · intro hv
      by_contra n
      rcases lt_or_gt_of_ne n with neg | pos
      · have l := sign (conj z) (by simpa only [norm_conj] using nz) (by simpa only [norm_conj] using sm)
          (by simpa only [conj_im,neg_pos] using neg)
        rw [ref,mul_neg,← im z,hv,neg_zero] at l
        exact lt_irrefl _ l
      · exact (upper z nz sm pos).ne' hv
    · intro hz
      have eq : conj z=z := by apply Complex.ext <;> simp [hz]
      rw [eq] at ref
      rw [im,show (F z).re=0 by linarith, mul_zero]
  have unbound (K : ℝ) : ∃ᶠ z in 𝓝[≠] (0:ℂ), K<‖G z‖ := by
    apply (high (K/‖a‖)).mono
    intro z h
    change K<‖a*F z‖
    rw [norm_mul,mul_comm,← div_lt_iff₀ (norm_pos_iff.mpr an)]
    exact h.trans_le (Complex.re_le_norm _)
  obtain ⟨mg,og,_,_⟩ := punctured_pick_unbounded_simple_pole rp
    (fun z n s => (hol z n s).const_mul a) realp upper unbound
  have eq : F = (fun _ : ℂ => a⁻¹) * G := by funext z; simp [G,an]
  have mc := MeromorphicAt.const a⁻¹ (0:ℂ)
  have mf : MeromorphicAt F 0 := eq ▸ mc.mul mg
  have of' : meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) := by
    rw [eq,meromorphicOrderAt_mul mc mg,og,meromorphicOrderAt_const]
    simp [an]
  exact ⟨mf,of',mf.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜:=ℂ) (n := (-1:ℤ)) (by norm_num) of'⟩

end TwoAxisHelicoid.Paper
