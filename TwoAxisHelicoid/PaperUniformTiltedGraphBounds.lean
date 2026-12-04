import TwoAxisHelicoid.PaperFilledGraphInteriorControl
import TwoAxisHelicoid.TiltFromThinness
import TwoAxisHelicoid.GraphMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix
open scoped Topology ContDiff

private theorem slope_variation {u : ℂ→ℝ} (z w : ℂ) :
    ‖fderiv ℝ u w-fderiv ℝ u z‖≤‖utsMgGrad u w-utsMgGrad u z‖ := by
  let A := fderiv ℝ u w-fderiv ℝ u z
  have eq : utsMgGrad A (0:ℂ) = utsMgGrad u w-utsMgGrad u z := by
    unfold utsMgGrad
    rw [A.hasFDerivAt.fderiv]
    rfl
  have h := norm_fderiv_le_norm_utsMgGrad (u:=(A:ℂ→ℝ)) (a:=(0:ℂ))
  rwa [A.hasFDerivAt.fderiv,eq] at h

/-- Uniform first-derivative variation, speed, and nondegeneracy for
rotated centered height graphs in the actual Cartesian norm. -/
theorem tilted_filled_graph_derivative_bounds
    {u : ℂ→ℝ} {r K : ℝ} (rp : 0<r) (T : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (hi : ‖T.toContinuousLinearMap‖≤K) (lo : ‖T.symm.toContinuousLinearMap‖≤K)
    (sm : ∀ z∈ball (0:ℂ) r,ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z)
    (slope : ∀ z∈ball (0:ℂ) r,‖fderiv ℝ u z‖≤1/100) :
    (∀ z∈ball (0:ℂ) (r/4), DifferentiableAt ℝ (T ∘ euclideanGraph u) z ∧
      ‖fderiv ℝ (T ∘ euclideanGraph u) z‖≤K ∧
      ∀ v:ℂ,‖v‖≤(2*K)*‖fderiv ℝ (T ∘ euclideanGraph u) z v‖) ∧
    (∀ z∈ball (0:ℂ) (r/4),∀ w∈ball (0:ℂ) (r/4),
      ‖fderiv ℝ (T ∘ euclideanGraph u) w-fderiv ℝ (T ∘ euclideanGraph u) z‖≤
        (K*(172032/r))*‖w-z‖) := by
  have Kp : 0≤K := (norm_nonneg _).trans hi
  have sub := ball_subset_ball (x:=(0:ℂ)) (show r/4≤r by linarith)
  have du z (hz:z∈ball (0:ℂ) (r/4)) := (sm z (sub hz)).1.differentiableAt (by simp)
  have data z (hz:z∈ball (0:ℂ) (r/4)) := T.hasFDerivAt.comp z
    ((euclideanGraph_contDiffAt (sm z (sub hz)).1).differentiableAt (by simp)).hasFDerivAt
  have form z (hz:z∈ball (0:ℂ) (r/4)) (v:ℂ) :
      fderiv ℝ (T ∘ euclideanGraph u) z v=T ![v.re,v.im,fderiv ℝ u z v] := by
    rw [(data z hz).fderiv]
    change T (fderiv ℝ (euclideanGraph u) z v)=_
    rw [euclideanGraph_fderiv (du z hz)]
  have upper (b:Fin 3→ℝ) := (T.toContinuousLinearMap.le_opNorm b).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg b))
  have lower (b:Fin 3→ℝ) : ‖b‖ ≤ K*‖T b‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] using
      (T.symm.toContinuousLinearMap.le_opNorm (T b)).trans (mul_le_mul_of_nonneg_right lo (norm_nonneg _))
  constructor
  · intro z hz
    refine ⟨(data z hz).differentiableAt,ContinuousLinearMap.opNorm_le_bound _ Kp ?_,?_⟩
    · intro v
      rw [form z hz]
      apply (upper _).trans
      apply mul_le_mul_of_nonneg_left _ Kp
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro i
      fin_cases i
      · exact abs_re_le_norm v
      · exact abs_im_le_norm v
      · apply ((fderiv ℝ u z).le_opNorm v).trans
        exact (mul_le_mul_of_nonneg_right ((slope z (sub hz)).trans (by norm_num : (1:ℝ)/100≤1))
          (norm_nonneg v)).trans_eq (one_mul _)
    · intro v
      let b : Fin 3→ℝ := ![v.re,v.im,fderiv ℝ u z v]
      have e : |v.re|≤‖b‖ := norm_le_pi_norm b 0
      have i : |v.im|≤‖b‖ := norm_le_pi_norm b 1
      have a := Complex.norm_le_abs_re_add_abs_im v
      rw [form z hz]
      calc
        ‖v‖ ≤ 2*‖b‖ := by linarith
        _ ≤ 2*(K*‖T b‖) := by linarith [lower b]
        _ = _ := by ring
  · intro z hz w hw
    have osc := (filled_minimal_graph_uniform_curvature_and_tilt rp sm
      (fun z h=>slope z h.1)).2 z hz w hw
    rw [dist_eq_norm] at osc
    have slopeVar := (slope_variation (u:=u) z w).trans osc
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖fderiv ℝ (T ∘ euclideanGraph u) w v - fderiv ℝ (T ∘ euclideanGraph u) z v‖≤_
    rw [form z hz,form w hw,← map_sub]
    apply (upper _).trans
    rw [mul_assoc, mul_assoc, ←mul_assoc ((172032:ℝ)/r)]
    apply mul_le_mul_of_nonneg_left _ Kp
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simp
      positivity
    · simp
      positivity
    · exact ((fderiv ℝ u w-fderiv ℝ u z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right slopeVar (norm_nonneg v))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.tilted_filled_graph_derivative_bounds
