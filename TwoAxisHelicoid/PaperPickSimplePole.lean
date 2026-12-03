import TwoAxisHelicoid.PaperPickMeromorphic
import TwoAxisHelicoid.PaperPickVerticalGrowth
import TwoAxisHelicoid.AlignedEndDoublePoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bornology
open scoped Topology

/-- A holomorphic isolated Pick singularity is at most a simple pole. When
the germ is unbounded the pole and the double pole of its derivative are exact. -/
theorem punctured_pick_unbounded_simple_pole {F : ℂ → ℂ} {R : ℝ} (rp : 0<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z)
    (realLine : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → ((F z).im=0 ↔ z.im=0))
    (positive : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0<(F z).im)
    (unb : ∀ C : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), C < ‖F z‖) :
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv F) 0 ∧ meromorphicOrderAt (deriv F) 0 = ((-2:ℤ):WithTop ℤ) := by
  have m := meromorphic_of_punctured_pick rp hol realLine (fun z n s i => (positive z n s i).le)
  have neg : meromorphicOrderAt F 0 < 0 := by
    by_contra! ge
    obtain ⟨b,t⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg m).mpr ge
    have bounded := t.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))
    obtain ⟨z,hi,lo⟩ := ((unb (‖b‖+1)).and_eventually bounded).exists
    exact hi.not_ge lo.le
  let ray := fun y : ℝ => (y:ℂ)*I
  have tp : Tendsto ray (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have c : Continuous ray := continuous_ofReal.mul continuous_const
      simpa [ray] using c.continuousAt.continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with y yp
      exact mul_ne_zero (ofReal_ne_zero.mpr (show 0<y from yp).ne') I_ne_zero
  obtain ⟨C,bd⟩ := punctured_pick_vertical_growth rp hol positive
  have bound : ∃ K : ℝ, ∀ᶠ y in 𝓝[>] (0:ℝ), ‖ray y‖*‖F (ray y)‖≤K := by
    refine ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin,bd] with y yp h
    simpa [ray,Real.norm_eq_abs,abs_of_pos (show 0<y from yp)] using h
  have o := meromorphic_order_simple_of_ray tp m
    ((tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg neg)).comp tp) bound
  exact ⟨m,o,m.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (n := (-1:ℤ)) (by norm_num) o⟩

end TwoAxisHelicoid.Paper
