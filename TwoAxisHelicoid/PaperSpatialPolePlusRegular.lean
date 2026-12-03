import TwoAxisHelicoid.PaperSpatialPoleObstruction
import Mathlib.Analysis.Meromorphic.Order

open Complex Filter Set
open scoped Topology
namespace TwoAxisHelicoid.Paper

/-- An end with one meromorphic horizontal principal part and one regular
real C¹ correction of either orientation cannot be embedded when the pole is multiple. -/
theorem not_injOn_spatial_pole_add_regular {P B H : ℂ → ℂ} {h : ℂ → ℝ} {m : ℕ}
    (hm : 1 < m) (hP : MeromorphicAt P 0)
    (ord : meromorphicOrderAt P 0 = (((-(m : ℤ)) : ℤ) : WithTop ℤ))
    (hB : ContDiffAt ℝ 1 B 0)
    (hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), H z = P z + B z)
    {s : Set ℂ} (hs : s ∈ 𝓝[≠] (0 : ℂ)) (hc : ContinuousOn h s) :
    ¬ InjOn (fun z => (H z, h z)) s := by
  obtain ⟨u, au, un, germ⟩ := (meromorphicOrderAt_eq_int_iff hP).mp ord
  let A := fun z : ℂ => u z + z ^ m * B z
  have aA : ContDiffAt ℝ 1 A 0 := ((au.contDiffAt : ContDiffAt ℂ 1 u 0).restrict_scalars ℝ).add
    ((contDiffAt_id.pow m).mul hB)
  have A0 : A 0 ≠ 0 := by simpa [A, zero_pow (by omega : m ≠ 0)] using un
  apply not_injOn_spatial_unit_pole hm aA A0 _ hs hc
  filter_upwards [germ, hg, self_mem_nhdsWithin] with z hz e hn
  have nz : z ≠ 0 := hn
  have perm := hz
  simp only [sub_zero, zpow_neg, zpow_natCast, smul_eq_mul] at perm
  rw [e, perm]
  change (z ^ m)⁻¹ * u z + B z = (u z + z ^ m * B z) / z ^ m
  field_simp

end TwoAxisHelicoid.Paper
