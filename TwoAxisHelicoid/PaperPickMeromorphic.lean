import TwoAxisHelicoid.PaperPickRealRays

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology

private theorem monotone_rays_skip_interval {f : ℝ → ℝ} {R : ℝ} (rp : 0<R)
    (up : MonotoneOn f (Ioo 0 R)) (down : MonotoneOn f (Ioo (-R) 0)) :
    ∃ (δ a b : ℝ), 0<δ ∧ δ≤R ∧ a<b ∧ ∀ x : ℝ, 0 < |x| → |x| < δ → f x∉Icc a b := by
  let m := f (-(R/2))
  have hR : 0<R/2 := half_pos rp
  have small : R/2 < R := half_lt_self rp
  have left (x : ℝ) (neg : x<0) (size : |x| < R/2) : m ≤ f x := by
    have s := (abs_lt.mp size).1
    exact down ⟨by linarith,by linarith⟩ ⟨by linarith,neg⟩ s.le
  by_cases can : ∃ t∈Ioo (0:ℝ) (R/2), f t ≤ m-3
  · obtain ⟨t,ht,ft⟩ := can
    refine ⟨t,m-2,m-1,ht.1,ht.2.le.trans small.le,by linarith,?_⟩
    intro x nz size inside
    by_cases n : x<0
    · linarith [left x n (size.trans ht.2),inside.2]
    · have xp : 0<x := lt_of_le_of_ne (le_of_not_gt n) (Ne.symm (abs_pos.mp nz))
      have xt : x<t := (le_abs_self _).trans_lt size
      linarith [up ⟨xp,xt.trans (ht.2.trans small)⟩ ⟨ht.1,ht.2.trans small⟩ xt.le,inside.1]
  · refine ⟨R/2,m-5,m-4,hR,small.le,by linarith,?_⟩
    intro x nz size inside
    by_cases n : x<0
    · linarith [left x n size,inside.2]
    · have xp : 0<x := lt_of_le_of_ne (le_of_not_gt n) (Ne.symm (abs_pos.mp nz))
      exact can ⟨x,⟨xp,(le_abs_self _).trans_lt size⟩,by linarith [inside.2]⟩

/-- A punctured holomorphic map which preserves the sign of the imaginary
part extends meromorphically through the center. No isolated-singularity
classification stronger than removability is invoked. -/
theorem meromorphic_of_punctured_pick {F : ℂ → ℂ} {R : ℝ} (rp : 0<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ F z)
    (realLine : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → ((F z).im=0 ↔ z.im=0))
    (positive : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0≤(F z).im) : MeromorphicAt F 0 := by
  obtain ⟨up,down⟩ := pick_real_rays_monotone (F := F) (R := R)
    (fun z n s => ⟨hol z n s,(realLine z n s).mpr,positive z n s⟩)
  obtain ⟨δ,a,b,pos,small,ab,missing⟩ := monotone_rays_skip_interval rp up down
  apply meromorphic_of_avoided_real_segment (F := F) ab
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z nz h
    exact hol z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp h)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) pos)] with z nz hs
    have sp : ‖z‖<δ := mem_ball_zero_iff.mp hs
    have n : 0<‖z‖ := norm_pos_iff.mpr nz
    intro x hx eq
    have im := (realLine z n (sp.trans_le small)).mp (by rw [eq,ofReal_im])
    have e : (z.re:ℂ)=z := by apply Complex.ext <;> simp [im]
    have norm : |z.re|=‖z‖ := by rw [← Real.norm_eq_abs,← Complex.norm_real,e]
    have wrong := missing z.re (norm.symm ▸ n) (norm.symm ▸ sp)
    rw [e,eq,ofReal_re] at wrong
    exact wrong hx

end TwoAxisHelicoid.Paper
