import TwoAxisHelicoid.PaperHalfplanePole
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

/-- A holomorphic map of a deleted disk into the slit plane is meromorphic at
the puncture. Its holomorphic square root omits the disk of radius 1 about -1. -/
theorem meromorphic_of_slit_plane_at_puncture {V : ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ V z ∧ V z ∈ slitPlane) :
    MeromorphicAt V 0 := by
  let S := fun z => exp (log (V z)/2)
  have dS : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ S z := by
    filter_upwards [hol] with z h
    exact ((h.1.clog h.2).div_const 2).cexp
  have miss : ∀ᶠ z in 𝓝[≠] (0:ℂ), 1 ≤ ‖S z - (-1:ℂ)‖ := by
    filter_upwards [hol] with z h
    have argpos := neg_pi_lt_arg (V z)
    have argneg := arg_le_pi (V z)
    have ang : 0 ≤ Real.cos ((V z).arg / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
    have reS : 0 ≤ (S z).re := by
      change 0 ≤ (exp (log (V z)/2)).re
      rw [exp_re]
      apply mul_nonneg (Real.exp_pos _).le
      simpa only [div_ofNat_im,log_im] using ang
    have lo := Complex.re_le_norm (S z - (-1:ℂ))
    simp only [sub_neg_eq_add,add_re,one_re] at lo ⊢
    linarith
  have m := meromorphic_puncture_of_omitted_disk dS zero_lt_one miss
  apply (m.pow 2).congr
  filter_upwards [hol] with z h
  change exp (log (V z)/2)^2=V z
  rw [sq,← exp_add,show log (V z)/2+log (V z)/2=log (V z) by ring,exp_log (mem_slitPlane_iff_arg.mp h.2).2]

/-- Omitting a real segment allows a meromorphic extension across the puncture. -/
theorem meromorphic_of_avoided_real_segment {F : ℂ → ℂ} {a b : ℝ} (ab : a < b)
    (hol : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z)
    (miss : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ x∈Icc a b, F z≠(x:ℂ)) :
    MeromorphicAt F 0 := by
  let V := fun z => (F z-(a:ℂ))/(F z-(b:ℂ))
  have slit (x : ℂ) (away : ∀ t∈Icc a b,x≠(t:ℂ)) : (x-(a:ℂ))/(x-(b:ℂ)) ∈ slitPlane := by
    have ne := sub_ne_zero.mpr (away b (right_mem_Icc.mpr ab.le))
    by_cases Im : x.im=0
    · have rx : x=(x.re:ℂ) := by apply Complex.ext <;> simp [Im]
      have out : ¬ x.re∈Icc a b := fun h => away x.re h rx
      have hx : 0 < (x.re-a)/(x.re-b) := by
        by_cases lt : x.re < a
        · exact div_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr (lt.trans ab))
        · have g : b < x.re := lt_of_not_ge (fun h => out ⟨le_of_not_gt lt,h⟩)
          exact div_pos (sub_pos.mpr (ab.trans g)) (sub_pos.mpr g)
      apply Or.inl
      have rx' : (x-(a:ℂ))/(x-(b:ℂ)) = (((x.re-a)/(x.re-b):ℝ):ℂ) := by push_cast;rw [←rx]
      simpa only [rx',ofReal_re] using hx
    · apply Or.inr
      rw [Complex.div_im]
      simp only [sub_im,ofReal_im,sub_zero,sub_re,ofReal_re]
      intro h
      have hden : normSq (x-(b:ℂ)) ≠ 0 := by rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr ne)
      field_simp [hden] at h
      exact (mul_ne_zero Im (sub_ne_zero.mpr ab.ne)) (by linear_combination h)
  have m : MeromorphicAt V 0 := meromorphic_of_slit_plane_at_puncture (by
    filter_upwards [hol,miss] with z hz away
    exact ⟨(hz.sub_const _).div (hz.sub_const _) (sub_ne_zero.mpr (away b (right_mem_Icc.mpr ab.le))),slit _ away⟩)
  apply (((m.mul (MeromorphicAt.const (b:ℂ) 0)).sub (MeromorphicAt.const (a:ℂ) 0)).div
    (m.sub (MeromorphicAt.const (1:ℂ) 0))).congr
  filter_upwards [miss] with z away
  have ne : F z-(b:ℂ) ≠ 0 := sub_ne_zero.mpr (away b (right_mem_Icc.mpr ab.le))
  have va : V z-1≠0 := by
    intro h
    have eq := sub_eq_zero.mp h
    have j := (div_eq_iff ne).mp eq
    exact (show (a:ℂ)≠(b:ℂ) by exact_mod_cast ab.ne) (by linear_combination -j)
  change (V z*(b:ℂ)-a)/(V z-1)=F z
  apply (div_eq_iff va).mpr
  dsimp only [V]
  field_simp [ne]
  ring

end TwoAxisHelicoid.Paper
