import TwoAxisHelicoid.PaperOmittedRealSegment
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology

private theorem pick_real_derivative {F : ℂ → ℂ} {x : ℝ}
    (hF : DifferentiableAt ℂ F (x:ℂ)) (hx : (F (x:ℂ)).im=0)
    (pos : ∀ᶠ z in 𝓝 (x:ℂ), 0 < z.im → 0 ≤ (F z).im) :
    0 ≤ (deriv F (x:ℂ)).re := by
  let k := fun w : ℂ => -I*F ((x:ℂ)+I*w)
  have d := (hF.hasDerivAt.comp_of_eq (0:ℂ)
    (((hasDerivAt_id (0:ℂ)).const_mul I).const_add (x:ℂ)) (by simp)).const_mul (-I)
  have dk : HasDerivAt k (deriv F (x:ℂ)) 0 := by
    convert d using 1
    · rfl
    · change deriv F (x:ℂ) = -I*(deriv F (x:ℂ)*(I*1))
      linear_combination (deriv F (x:ℂ))*Complex.I_sq
  let g := fun t : ℝ => (k (t:ℂ)).re
  have dg : HasDerivAt g (deriv F (x:ℂ)).re 0 := by
    simpa only [ofReal_zero] using (show HasDerivAt k (deriv F (x:ℂ)) ((0:ℝ):ℂ) from dk).real_of_complex
  have gp (t : ℝ) : g t = (F ((x:ℂ)+I*(t:ℂ))).im := by simp [g,k,Complex.mul_re]
  have g0 : g 0=0 := by simpa only [gp,ofReal_zero,mul_zero,add_zero] using hx
  have map : Tendsto (fun t : ℝ => (x:ℂ)+I*(t:ℂ)) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have h : Continuous (fun t : ℝ => (x:ℂ)+I*(t:ℂ)) := by fun_prop
    simpa using h.continuousAt.continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi (0:ℝ))
  apply ge_of_tendsto (dg.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ)⊆{0}ᶜ from fun t h => (show 0<t from h).ne')))
  filter_upwards [self_mem_nhdsWithin,map.eventually pos] with t ht h
  have tp : 0<t := ht
  rw [slope_def_field,sub_zero,g0,sub_zero,gp]
  exact div_nonneg (h (by simpa using tp)) tp.le

/-- A holomorphic germ preserving the two sides of the real axis is monotone
on each of the two real rays ending at the isolated puncture. -/
theorem pick_real_rays_monotone {F : ℂ → ℂ} {R : ℝ}
    (reg : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z ∧
      (z.im=0 → (F z).im=0) ∧ (0<z.im → 0≤(F z).im)) :
    MonotoneOn (fun t : ℝ => (F t).re) (Ioo 0 R) ∧ MonotoneOn (fun t : ℝ => (F t).re) (Ioo (-R) 0) := by
  have localD {x : ℝ} (h1 : 0<‖(x:ℂ)‖) (h2 : ‖(x:ℂ)‖<R) :
      HasDerivAt (fun t : ℝ => (F t).re) (deriv F (x:ℂ)).re x ∧ 0≤(deriv F (x:ℂ)).re := by
    have h := reg x h1 h2
    refine ⟨h.1.hasDerivAt.real_of_complex,pick_real_derivative h.1 (h.2.1 rfl) ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1,
      (isOpen_lt continuous_norm continuous_const).mem_nhds h2] with z p q using (reg z p q).2.2
  have mono {s : Set ℝ} (cv : Convex ℝ s) (sub : ∀ t∈s, 0<‖(t:ℂ)‖ ∧ ‖(t:ℂ)‖<R) :
      MonotoneOn (fun t : ℝ => (F t).re) s := by
    have h (x : ℝ) (hx : x∈s) := localD (sub x hx).1 (sub x hx).2
    apply monotoneOn_of_deriv_nonneg cv
    · exact fun x hx => (h x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (h x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x (interior_subset hx)).1.deriv]
      exact (h x (interior_subset hx)).2
  constructor
  · apply mono (convex_Ioo 0 R)
    intro t ht
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1] using (show 0<t ∧ t<R from ht)
  · apply mono (convex_Ioo (-R) 0)
    intro t ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg ht.2]
    exact ⟨neg_pos.mpr ht.2,neg_lt.mp ht.1⟩

end TwoAxisHelicoid.Paper
