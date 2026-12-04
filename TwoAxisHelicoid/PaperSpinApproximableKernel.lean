import TwoAxisHelicoid.PaperCutoffCauchyParametrix
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Algebra.Module.LinearMap.FiniteRange

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric Module
open scoped Topology Pointwise

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
variable (μ : Measure K) [IsFiniteMeasure μ]

omit [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] [IsFiniteMeasure μ] in
private theorem spinIntegrableKernel_mul (k : K → X) (hk : Integrable k μ) (f : C(K,ℂ)) :
    Integrable (fun w=>f w • k w) μ :=
  hk.locallyIntegrable.integrable_smul_left_of_hasCompactSupport f.continuous (HasCompactSupport.of_compactSpace _)

private def spinIntegrableKernelOp (k : K → X) (hk : Integrable k μ) : C(K,ℂ) →L[ℂ] X := by
  let T : C(K,ℂ) →ₗ[ℂ] X := {
    toFun := fun f=>∫ w,f w • k w ∂μ
    map_add' := by
      intro f g
      simp only [ContinuousMap.add_apply,add_smul,integral_add (spinIntegrableKernel_mul μ k hk f)
        (spinIntegrableKernel_mul μ k hk g)]
    map_smul' := by
      intro c f
      simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ (fun w=>mul_smul c (f w) (k w)) }
  apply T.mkContinuous (∫ w,‖k w‖ ∂μ)
  intro f
  calc
    ‖T f‖ ≤ ∫ w,‖f w‖*‖k w‖ ∂μ := by
      change ‖∫ w,f w • k w ∂μ‖ ≤ _
      simpa only [norm_smul] using norm_integral_le_integral_norm (fun w=>f w • k w) (μ:=μ)
    _ ≤ ∫ w,‖f‖*‖k w‖ ∂μ := by
      have inte : Integrable (fun w=>‖f w‖*‖k w‖) μ := by simpa only [norm_smul] using (spinIntegrableKernel_mul μ k hk f).norm
      exact integral_mono inte (hk.norm.const_mul _) (fun w=>mul_le_mul_of_nonneg_right (f.norm_coe_le_norm w) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul,mul_comm]

private theorem spinSimpleKernel_finite (g : SimpleFunc K X) :
    (spinIntegrableKernelOp μ g (g.integrable_of_isFiniteMeasure)).toLinearMap.HasFiniteRange := by
  classical
  let S := Submodule.span ℂ (Set.range g)
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ g.finite_range
  let v : SimpleFunc K S := g.map (fun a=>if h:a∈S then ⟨a,h⟩ else 0)
  have val (w : K) : (v w).val = g w := by
    have mem : g w∈S := Submodule.subset_span ⟨w,rfl⟩
    simp [v,mem]
  let F := spinIntegrableKernelOp μ v v.integrable_of_isFiniteMeasure
  have eq : (spinIntegrableKernelOp μ g g.integrable_of_isFiniteMeasure).toLinearMap = S.subtype.comp F.toLinearMap := by
    ext1 f
    change (∫ w,f w • g w ∂μ) = S.subtypeL (∫ w,f w • v w ∂μ)
    rw [← S.subtypeL.integral_comp_comm (spinIntegrableKernel_mul μ v v.integrable_of_isFiniteMeasure f)]
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>congrArg (fun x : X=>f w • x) (val w).symm)
  rw [eq]
  exact (LinearMap.HasFiniteRange.of_finite_dom (f:=S.subtype)).comp_right _

/-- Finite-rank approximation in operator norm of the actual compact kernel
operator. This supplies the stronger approximation used in a finite-rank
perturbation proof of the Fredholm property. -/
theorem spinCompactKernelOperator_approximable (k : C(K,X)) (eps : ℝ) (he : 0<eps) :
    ∃ F : C(K,ℂ) →L[ℂ] X, F.toLinearMap.HasFiniteRange ∧ ‖spinCompactKernelOperator μ k - F‖ < eps := by
  let mass := μ.real univ
  have hm : 0≤mass := measureReal_nonneg
  let delta := eps/(mass+1)
  have hd : 0<delta := div_pos he (by positivity)
  let h (w : K × Unit) := k w.1
  obtain ⟨g0,approx⟩ := (HasCompactSupport.of_compactSpace h).exists_simpleFunc_approx_of_prod
    (k.continuous.comp continuous_fst) hd
  let g := g0.comp (fun w : K=>(w,())) (measurable_id.prodMk measurable_const)
  have approx' (w : K) : ‖k w - g w‖ ≤ delta := by
    have z := (approx (w,())).le
    rwa [dist_eq_norm] at z
  let F := spinIntegrableKernelOp μ g g.integrable_of_isFiniteMeasure
  refine ⟨F,spinSimpleKernel_finite μ g,lt_of_le_of_lt (b:=delta*mass) ?_ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ delta*mass by positivity)
    intro f
    let Q (w : K) := f w • (k w-g w)
    have int1 := spinIntegrableKernel_mul μ k
      (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) f
    have int2 := spinIntegrableKernel_mul μ g g.integrable_of_isFiniteMeasure f
    have eq : (spinCompactKernelOperator μ k - F) f = ∫ w,Q w ∂μ := by
      change (∫ w,f w • k w ∂μ) - (∫ w,f w • g w ∂μ) = _
      rw [← integral_sub int1 int2]
      apply integral_congr_ae
      exact ae_of_all _ (fun w=>(smul_sub _ _ _).symm)
    rw [eq]
    have b : ∀ᵐ w ∂μ,‖Q w‖ ≤ ‖f‖*delta := ae_of_all _ (fun w=>
      (norm_smul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm w) (approx' w) (norm_nonneg _) (norm_nonneg _)))
    exact (norm_integral_le_of_norm_le_const b).trans_eq (by dsimp [mass]; ring)
  · dsimp [delta]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactKernelOperator_approximable
