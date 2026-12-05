import TwoAxisHelicoid.PaperOnEveryEmbeddedConformalHarmonicPhysicalLeafAnyGenuineLocalConformalPatchPullsBackTheSameGlobalConjugateWithGradientBoundedByItsOwnLocalTrueHeightGradient
import TwoAxisHelicoid.PaperHarmonicLowPlaqueChords
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- Every positive conformal chart on an embedded harmonic disk controls the same global conjugate by a quarter of the actual central height throughout a prescribed smaller concentric disk. This uniform estimate is independent of how deeply the chart travels in the global disk parameter. -/
theorem the_oscillation_of_one_physical_conjugate_on_a_small_conformal_plaque_of_a_genuine_positive_leaf_is_controlled_by_its_actual_central_height
    (Z:ℂ→E3)(F:ℂ→ℂ)(h φ:E3→ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
       (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀w∈complexUnitDisk,(F w).re=h (Z w) ∧ (F w).im=φ (Z w))
    (X:ℂ→E3){R:ℝ}(rp:0<R)(lands:∀z∈ball (0:ℂ) R,X z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (regPatch:∀z∈ball (0:ℂ) R,ContDiffAt ℝ ∞ X z ∧
       (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z))
    (harm:HarmonicOnNhd (h ∘ X) (ball 0 R))(pos:∀w∈ball (0:ℂ) R,0<h (X w)):
    ∀u∈closedBall (0:ℂ) (R/256),|φ (X u)-φ (X 0)|≤h (X 0)/4:=by
  let K:=64*h (X 0)/R
  have hp:=pos 0 (mem_ball_self rp)
  have kp:0≤K:=by dsimp only [K];positivity
  let c:NNReal:=⟨K,kp⟩
  have chords:=(positive_harmonic_disk_quarter_height_chords rp harm pos).2
  have lip:LipschitzOnWith c (h ∘ X) (closedBall 0 (R/4)):=LipschitzOnWith.of_dist_le_mul (by
    intro u hu v hv
    rw [Real.dist_eq]
    change |h (X u)-h (X v)|≤K*dist u v
    exact chords v hv u hu)
  let S:=closedBall (0:ℂ) (R/256)
  have small:S⊆ball (0:ℂ) (R/4):=closedBall_subset_ball (by linarith)
  have dom:ball (0:ℂ) (R/4)⊆ball 0 R:=ball_subset_ball (by linarith)
  have grad(z:ℂ)(hz:z∈S):DifferentiableAt ℝ (φ ∘ X) z ∧ ‖fderiv ℝ (φ ∘ X) z‖≤K:=by
    have good:=dom (small hz)
    have inside:∀ᶠ u in 𝓝 z,X u∈range (fun w:complexUnitDisk=>Z (w:ℂ)):=by
      filter_upwards [isOpen_ball.mem_nhds good] with u hu using lands u hu
    obtain ⟨d,b⟩:=in_every_genuine_local_regular_conformal_patch_on_an_embedded_harmonic_disk_the_physical_conjugate_gradient_is_bounded_by_the_same_local_height_gradient Z F h φ emb geo an rep X (regPatch z good).1 inside (regPatch z good).2.1 (regPatch z good).2.2
    exact ⟨d,b.trans (norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (isOpen_ball.mem_nhds (small hz)) ball_subset_closedBall) lip)⟩
  intro u hu
  have zero:(0:ℂ)∈S:=mem_closedBall_self (by positivity)
  have chord:‖(φ ∘ X) u-(φ ∘ X) 0‖≤K*‖u-0‖:=(convex_closedBall (0:ℂ) (R/256)).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(grad z hz).1) (fun z hz=>(grad z hz).2) zero hu
  have us:=mem_closedBall_zero_iff.mp hu
  rw [Real.norm_eq_abs,sub_zero] at chord
  refine chord.trans ((mul_le_mul_of_nonneg_left us kp).trans_eq ?_)
  dsimp only [K]
  field_simp
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_oscillation_of_one_physical_conjugate_on_a_small_conformal_plaque_of_a_genuine_positive_leaf_is_controlled_by_its_actual_central_height
