import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.PlanarNestedCutoffs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology

theorem PaperSurface.physical_radius_cutoff (s : PaperSurface) {R : ℝ} (rp : 0 < R) :
    let X := coordinateToEuclidean ∘ s.position
    let f := fun p => (default : ContDiffBump (0:ℝ)) (‖X p‖^2/R^2)
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) ∧ (∀ p, ‖X p‖ ≤ R → f p = 1) ∧
      (tsupport f ⊆ X ⁻¹' closedBall 0 (2*R)) := by
  intro X f
  let χ : ContDiffBump (0:ℝ) := default
  have proper : IsProperMap X :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have xs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X := coordinateToEuclidean.contDiff.contMDiff.comp s.smooth
  have nn (p : s.carrier) : 0 ≤ ‖X p‖^2/R^2 := by positivity
  have sqpos : 0 < R^2 := sq_pos_of_pos rp
  have inside : tsupport f ⊆ X ⁻¹' closedBall 0 (2*R) := by
    apply closure_minimal _ (isClosed_closedBall.preimage proper.continuous)
    intro p hp
    have member : ‖X p‖^2/R^2 ∈ support χ := hp
    have near : ‖X p‖^2/R^2 ∈ ball (0:ℝ) 2 := by
      simpa only [χ.support_eq,show χ.rOut=2 from rfl] using member
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg (nn p)] at near
    change X p ∈ closedBall 0 (2*R)
    rw [mem_closedBall_zero_iff]
    nlinarith [(div_lt_iff₀ sqpos).mp near,sq_nonneg (‖X p‖-2*R)]
  refine ⟨χ.contDiff.contMDiff.comp ?_,(proper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport f) inside,
    fun p => ⟨χ.nonneg' _,χ.le_one⟩,?_,inside⟩
  · simp only [div_eq_mul_inv]
    exact (((contDiff_norm_sq ℝ).contMDiff.comp xs).mul (contMDiff_const (c := (R^2)⁻¹)) :
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun p => ‖X p‖^2*(R^2)⁻¹))
  · intro p small
    apply χ.one_of_mem_closedBall
    change dist (‖X p‖^2/R^2) 0 ≤ 1
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (nn p)]
    exact (div_le_one sqpos).mpr (pow_le_pow_left₀ (norm_nonneg _) small 2)

end TwoAxisHelicoid.Paper
