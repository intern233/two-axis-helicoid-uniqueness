import TwoAxisHelicoid.PaperRealDiameterMono
import TwoAxisHelicoid.PaperRealRayPole
import TwoAxisHelicoid.PaperOmittedRealSegment

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- A holomorphic function preserving the two signs of the imaginary part
near a punctured real diameter cannot have an essential or a multiple pole.
Frequent unboundedness rules out the removable case. -/
theorem simple_pole_of_half_disk_signs {H : ℂ → ℂ} {R : ℝ} (rp : 0<R)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ H z)
    (realpart : ∀ t : ℝ, 0 < |t| → |t|<R → (H t).im=0)
    (pos : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → 0<z.im → 0<(H z).im)
    (neg : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → z.im<0 → (H z).im<0)
    (high : ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K < ‖H z‖) :
    MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) := by
  let f := fun x : ℝ => (H x).re
  obtain ⟨plus,minus⟩ := real_diameter_strict_mono_on_puncture hol realpart pos
  obtain ⟨s,a,b,sp,sr,ab,omits⟩ := two_monotone_branches_omit_interval rp plus.monotoneOn minus.monotoneOn
  have pre {z : ℂ} (zp : 0<‖z‖) (zs : ‖z‖<R) (h : (H z).im=0) : z=(z.re:ℂ) := by
    apply Complex.ext
    · rfl
    simp only [ofReal_im]
    rcases lt_trichotomy z.im 0 with lo|eq|hi
    · exact ((neg z zp zs lo).ne h).elim
    · exact eq
    · exact ((pos z zp zs hi).ne' h).elim
  have omitC : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ t : ℝ, t∈Icc a b → H z≠(t:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) sp)] with z hn hs t ti eq
    have zp := norm_pos_iff.mpr (show z≠0 from hn)
    have sz := mem_ball_zero_iff.mp hs
    have same := pre zp (sz.trans sr) (by rw [eq,ofReal_im])
    have n : |z.re| = ‖z‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using (congrArg norm same).symm
    have val : (H (z.re:ℂ)).re=t := by rw [← same,eq,ofReal_re]
    exact omits z.re (n ▸ zp) (n ▸ sz) (val.symm ▸ ti)
  have d : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ H z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z hn hs
    exact hol z (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hs)
  have mer := meromorphicAt_of_omits_real_segment_of_differentiable ab d omitC
  have negative : meromorphicOrderAt H 0 < 0 := by
    by_contra! nonneg
    obtain ⟨c,tc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg mer).mpr nonneg
    have bd := tc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))
    obtain ⟨z,l,h⟩ := ((high (‖c‖+1)).and_eventually bd).exists
    exact h.not_ge l.le
  let t := R/2
  have tp : 0<t := half_pos rp
  have ts : t<R := half_lt_self rp
  let U := {z : ℂ | 0<‖z‖ ∧ ‖z‖<t ∧ f t < (H z).re ∧ (H z).im=0}
  have inner (z : ℂ) (hz : z∈U) : z=(z.re:ℂ) ∧ z.re∈Ioo (-R) 0 := by
    have same := pre hz.1 (hz.2.1.trans ts) hz.2.2.2
    have n : |z.re|=‖z‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using (congrArg norm same).symm
    have p : 0 < |z.re| := n ▸ hz.1
    have small : |z.re|<t := n ▸ hz.2.1
    have bad : z.re < 0 := by
      by_contra! lo
      have ap : 0<z.re := by rwa [abs_of_nonneg lo] at p
      have al : z.re<t := by rwa [abs_of_nonneg lo] at small
      have rel := plus.monotoneOn ⟨ap,al.trans ts⟩ ⟨tp,ts⟩ al.le
      change f z.re ≤ f t at rel
      have e : f z.re = (H z).re := congrArg (fun w => (H w).re) same.symm
      exact (not_lt_of_ge (e ▸ rel)) hz.2.2.1
    refine ⟨same,?_,bad⟩
    rw [abs_of_neg bad] at small
    linarith
  refine ⟨mer,simple_pole_of_real_ray_injectivity (B := f t) mer negative tp ?_⟩
  intro z hz w hw eq
  obtain ⟨zreal,zin⟩ := inner z hz
  obtain ⟨wreal,win⟩ := inner w hw
  have e : f z.re=f w.re := by dsimp [f]; rw [← zreal,← wreal,eq]
  exact zreal.trans ((congrArg ofReal (minus.injOn zin win e)).trans wreal.symm)

end TwoAxisHelicoid.Paper
