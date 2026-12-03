import TwoAxisHelicoid.PaperOriginalPhysicalRadiusCutoff
import TwoAxisHelicoid.SmoothRadialBump

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Topology

/-- Unlike a fixed-ratio Euclidean cutoff, this can transition in any
prescribed nonempty band of normalized radii. -/
def thinRadialProfile (t:ℝ) (ht:1<t):ContDiffBump (0:ℝ) :=
  ⟨1,t^2,zero_lt_one,by nlinarith only [sq_nonneg (t-1),ht]⟩

theorem thinRadialProfile_deriv_bound (t:ℝ) (ht:1<t) :
    ∃ C:ℝ,0≤C ∧ ∀ u:ℝ,|deriv (thinRadialProfile t ht) u|≤C := by
  let χ:=thinRadialProfile t ht
  obtain ⟨C,bd⟩:=χ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((show ContDiff ℝ ∞ χ from χ.contDiff).continuous_deriv (by simp))
  refine ⟨max C 0,le_max_right _ _,fun u=>?_⟩
  exact (show |deriv χ u|≤C from bd u).trans (le_max_left _ _)

/-- The cutoff sits inside the exact physical outer radius tR and is one
on the entire physical ball of radius R. -/
theorem PaperSurface.thin_radial_profile_cutoff (s:PaperSurface) {R t:ℝ} (rp:0<R) (ht:1<t):
    let X:=coordinateToEuclidean ∘ s.position
    let f:=fun p=>thinRadialProfile t ht (‖X p‖^2/R^2)
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      (∀ p,0≤f p ∧ f p≤1) ∧ (∀ p,‖X p‖≤R→f p=1) ∧
      tsupport f⊆X ⁻¹' closedBall 0 (t*R) := by
  intro X f
  let χ:=thinRadialProfile t ht
  have tp:0<t:=zero_lt_one.trans ht
  have proper:IsProperMap X:=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have xs:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=coordinateToEuclidean.contDiff.contMDiff.comp s.smooth
  have inside:tsupport f⊆X ⁻¹' closedBall 0 (t*R):=by
    apply closure_minimal _ (isClosed_closedBall.preimage proper.continuous)
    intro p hp
    have i:‖X p‖^2/R^2∈support χ:=hp
    rw [χ.support_eq,mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))] at i
    change ‖X p‖^2/R^2<t^2 at i
    have small:‖X p‖^2<(t*R)^2:=by simpa only [mul_pow] using (div_lt_iff₀ (sq_pos_of_pos rp)).mp i
    exact mem_closedBall_zero_iff.mpr ((lt_of_pow_lt_pow_left₀ 2 (mul_pos tp rp).le small).le)
  refine ⟨χ.contDiff.contMDiff.comp ?_,(proper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport _) inside,
    fun p=>⟨χ.nonneg' _,χ.le_one⟩,?_,inside⟩
  · simp only [div_eq_mul_inv]
    exact (((contDiff_norm_sq ℝ).contMDiff.comp xs).mul (contMDiff_const (c:=(R^2)⁻¹)) :
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun p=>‖X p‖^2*(R^2)⁻¹))
  · intro p small
    apply χ.one_of_mem_closedBall
    change dist (‖X p‖^2/R^2) 0≤1
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (div_le_one (sq_pos_of_pos rp)).mpr (pow_le_pow_left₀ (norm_nonneg _) small 2)

end TwoAxisHelicoid.Paper
