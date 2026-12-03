import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import TwoAxisHelicoid.PowerRightHalfPlaneSheets
import TwoAxisHelicoid.UnivalentAnalyticRegularity
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Bornology Topology
open scoped Topology

/-- The elementary omitted-disk form of the theorem on isolated singularities. -/
theorem meromorphic_puncture_of_omitted_disk {H : ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H z) {v : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (miss : ∀ᶠ z in 𝓝[≠] (0 : ℂ), δ ≤ ‖H z - v‖) : MeromorphicAt H 0 := by
  let g := fun z => (H z - v)⁻¹
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [hol, miss] with z hz hm
    exact (hz.sub_const _).inv (norm_pos_iff.mp (hδ.trans_le hm))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ)) (fun z => ‖g z - g 0‖) := by
    use δ⁻¹ + ‖g 0‖
    change ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖g z - g 0‖ ≤ δ⁻¹ + ‖g 0‖
    filter_upwards [miss] with z hm
    exact (norm_sub_le _ _).trans (add_le_add (by
      change ‖(H z - v)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv]; exact (inv_le_inv₀ (hδ.trans_le hm) hδ).mpr hm) le_rfl)
  let c := limUnder (𝓝[≠] (0 : ℂ)) g
  let G := Function.update g 0 c
  have heq : G =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Function.update_of_ne (show z ≠ 0 from hz) _ _
  have hcont : ContinuousAt G 0 := continuousAt_update_same.mpr
    (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb)
  have han : AnalyticAt ℂ G 0 := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hcont
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hne
    apply hz.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with q hq
    exact Function.update_of_ne (show q ≠ 0 from hq) _ _
  apply (han.meromorphicAt.inv.add (MeromorphicAt.const v 0)).congr
  filter_upwards [heq] with z hz
  change (G z)⁻¹ + v = H z
  rw [hz, show g z = _ from rfl, inv_inv, sub_add_cancel]

/-- For a pole whose right-half-plane preimages near the puncture are unique, the
pole must be simple. This only imposes injectivity over one half-plane. -/
theorem simple_pole_of_halfplane_injectivity {H : ℂ → ℂ} (hm : MeromorphicAt H 0)
    (negative : meromorphicOrderAt H 0 < 0) {R B : ℝ} (hR : 0 < R)
    (inj : Set.InjOn H {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R ∧ B < (H z).re}) :
    meromorphicOrderAt H 0 = ((-1:ℤ) : WithTop ℤ) := by
  obtain ⟨m, hmo⟩ := WithTop.ne_top_iff_exists.mp negative.ne_top
  have hmneg : m < 0 := WithTop.coe_lt_coe.mp (by rw [hmo, WithTop.coe_zero]; exact negative)
  cases m with
  | ofNat j => exact ((Int.natCast_nonneg j).not_gt hmneg).elim
  | negSucc j =>
    have order : meromorphicOrderAt H 0 = ((-(j.succ:ℤ):ℤ):WithTop ℤ) := hmo.symm
    by_cases hj : j = 0
    · subst j; exact hmo.symm
    exfalso
    have n : 1 < j.succ := by omega
    obtain ⟨f,k,_,ak,f0,k0,right,_,normal⟩ :=
      meromorphic_pole_power_coordinate hm (Nat.succ_pos j) order
    have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
      simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℂ))
    have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨kt,?_⟩
      filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
      exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
    have localData : ∀ᶠ w in 𝓝[≠] (0:ℂ), f (k w) = w ∧ 0 < ‖k w‖ ∧ ‖k w‖ < R ∧
        H (k w) = (w ^ j.succ)⁻¹ := by
      filter_upwards [right.filter_mono nhdsWithin_le_nhds, kp.eventually normal,
        kp.eventually self_mem_nhdsWithin, kt.eventually (ball_mem_nhds (0:ℂ) hR)] with w hi hn hz hs
      exact ⟨hi, norm_pos_iff.mpr hz, mem_ball_zero_iff.mp hs, by rw [hn, hi]⟩
    obtain ⟨d, hd, small⟩ := Metric.mem_nhdsWithin_iff.mp localData
    obtain ⟨z,w,ne,zp,zd,wp,wd,pow,high⟩ := distinct_small_equal_positive_power n hd B
    have get (u : ℂ) (hu : 0 < ‖u‖) (hs : ‖u‖ < d) := small (show u ∈ ball (0:ℂ) d ∩ {0}ᶜ
      from ⟨mem_ball_zero_iff.mpr hs, norm_pos_iff.mp hu⟩)
    obtain ⟨hz, hz1, hz2, hvz⟩ := get z zp zd
    obtain ⟨hw, hw1, hw2, hvw⟩ := get w wp wd
    have eq : H (k z) = H (k w) := by rw [hvz, hvw, pow]
    have hi : B < (H (k z)).re := hvz ▸ high
    have same := inj (show k z ∈ _ from ⟨hz1,hz2,hi⟩) (show k w ∈ _ from ⟨hw1,hw2,eq ▸ hi⟩) eq
    exact ne (hz.symm.trans ((congrArg f same).trans hw))

end TwoAxisHelicoid.Paper
