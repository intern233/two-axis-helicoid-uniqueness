import TwoAxisHelicoid.PaperPowerFiberHeightCollision
import TwoAxisHelicoid.PaperRealUnitPoleCoordinate

open Complex Filter Set Metric
open scoped Topology
namespace TwoAxisHelicoid.Paper

/-- Even an arbitrary continuous third coordinate cannot turn this horizontal pole
into an embedded end. All hypotheses are germs of the physical coordinates. -/
theorem not_injOn_spatial_unit_pole {A H : ℂ → ℂ} {h : ℂ → ℝ} {m : ℕ} (hm : 1 < m)
    (ha : ContDiffAt ℝ 1 A 0) (ha0 : A 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), H z = A z / z ^ m)
    {s : Set ℂ} (hs : s ∈ 𝓝[≠] (0 : ℂ)) (hc : ContinuousOn h s) :
    ¬ InjOn (fun z => (H z, h z)) s := by
  intro inj
  obtain ⟨e, es, e0, he⟩ := real_unit_pole_power_coordinate (by omega : 0 < m) ha ha0 hg
  have et : (0 : ℂ) ∈ e.target := e0 ▸ e.map_source es
  have k0 : e.symm 0 = 0 := (congrArg e.symm e0).symm.trans (e.left_inv es)
  have hk : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [k0] using (e.continuousAt_symm et).tendsto
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → z ∈ s ∧ H z = ((e z) ^ m)⁻¹ := by
    exact eventually_nhdsWithin_iff.mp ((show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ s from hs).and he)
  have target : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ e.target := e.open_target.mem_nhds et
  have both := target.and (hk near)
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff.mp both
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  have props {w : ℂ} (hw : ‖w‖ = r) : w ∈ e.target ∧
      e.symm w ∈ s ∧ H (e.symm w) = (w ^ m)⁻¹ := by
    have b := ball (show dist w 0 < δ by simpa only [dist_zero_right, hw] using hrδ)
    have right := e.right_inv b.1
    have kn : e.symm w ≠ 0 := by
      intro eq
      have w0 : w = 0 := right.symm.trans ((congrArg e eq).trans e0)
      simp [w0] at hw
      linarith
    exact ⟨b.1, (b.2 kn).1, by simpa only [right] using (b.2 kn).2⟩
  have hsc : ContinuousOn (h ∘ e.symm) (sphere 0 r) :=
    hc.comp (e.symm.continuousOn.mono (fun _ hw => (props (mem_sphere_zero_iff_norm.mp hw)).1))
      (fun _ hw => (props (mem_sphere_zero_iff_norm.mp hw)).2.1)
  obtain ⟨u, v, hne, hu, hv, pow, height⟩ := power_fiber_height_collision hm hr hsc
  have U := props hu
  have V := props hv
  have same := inj U.2.1 V.2.1 (Prod.ext ((U.2.2.trans (congrArg Inv.inv pow)).trans V.2.2.symm) height)
  exact hne ((e.right_inv U.1).symm.trans ((congrArg e same).trans (e.right_inv V.1)))

end TwoAxisHelicoid.Paper
