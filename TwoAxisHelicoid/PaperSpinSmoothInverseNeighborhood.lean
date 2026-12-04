import TwoAxisHelicoid.PaperSpinOpenSmoothCollars
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold
theorem spin_smooth_profile_near_regular_parameter {g : ℂ→ℂ} {S N : ℂ→ℝ} {z : ℂ}
    {L : ℂ ≃L[ℝ] ℂ} (ld : HasStrictFDerivAt g (L : ℂ→L[ℝ]ℂ) z)
    (smooth : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ g x) (sn : ContDiff ℝ ∞ N)
    (corr : S ∘ g =ᶠ[𝓝 z] N) : ∀ᶠ w in 𝓝 (g z), ContDiffAt ℝ ∞ S w := by
  have dz : (fderiv ℝ g z).IsInvertible := ⟨L,ld.hasFDerivAt.fderiv.symm⟩
  have openInv : ∀ᶠ x in 𝓝 z, (fderiv ℝ g x).IsInvertible :=
    (smooth.self_of_nhds.fderiv_right (m:=0) (by simp)).continuousAt dz.eventually_nhds
  rw [←ld.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [smooth,openInv,corr.eventually_nhds] with x gx inv eq
  obtain ⟨A,hA⟩ := inv
  have da : HasFDerivAt g (A : ℂ→L[ℝ]ℂ) x := hA ▸ (gx.differentiableAt (by simp)).hasFDerivAt
  have sg : ContDiffAt ℝ ∞ (S ∘ g) x := sn.contDiffAt.congr_of_eventuallyEq eq
  let v := gx.localInverse da (by simp)
  have sv : ContDiffAt ℝ ∞ v (g x) := gx.to_localInverse da (by simp)
  have vx : v (g x)=x := gx.localInverse_apply_image da (by simp)
  have back : ∀ᶠ w in 𝓝 (g x),g (v w)=w := (gx.hasStrictFDerivAt' da (by simp)).eventually_right_inverse
  exact ((vx ▸ sg).comp (g x) sv).congr_of_eventuallyEq (back.mono (fun w hw=>congrArg S hw.symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_smooth_profile_near_regular_parameter
