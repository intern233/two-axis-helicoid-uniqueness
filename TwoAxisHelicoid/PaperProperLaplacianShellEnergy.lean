import TwoAxisHelicoid.PaperDescendingShellMultiplier
import TwoAxisHelicoid.PaperNoncompactPotentialCutoffGreen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped ContDiff Manifold ENNReal TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
local instance : MeasurableSpace M:=borel M
local instance : BorelSpace M:=⟨rfl⟩

/-- The total variation of the intrinsic Laplacian of a proper smooth exhaustion
controls its Dirichlet energy on every unit-width shell by one common constant. -/
theorem proper_integrable_laplacian_controls_shell_energy
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (u:M→ℝ) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (esc:Tendsto u (cocompact M) atTop)
    (mass:Integrable (ΔG (I:=𝓘(ℝ,ℂ)) g ⟨u,sm⟩) (riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)):
    ∃ C:ℝ,∀n:ℕ,(∫⁻q in {q|(n:ℝ)≤u q ∧ u q<(n:ℝ)+1}, ENNReal.ofReal (normGradSqFun g u q)
      ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g))≤ENNReal.ofReal C:=by
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let D:=ΔG (I:=𝓘(ℝ,ℂ)) g ⟨u,sm⟩
  let V:=gradG (I:=𝓘(ℝ,ℂ)) g ⟨u,sm⟩
  let W:=normGradSqFun g u
  obtain ⟨B,bp,mul⟩:=exists_descending_shell_multiplier
  refine ⟨B*(∫q,|D q| ∂μ),fun n=>?_⟩
  obtain ⟨F,sF,bound,neg,one,zero⟩:=mul n
  let f:=F ∘ u
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f:=sF.contMDiff.comp sm
  obtain ⟨K,hK,off⟩:=mem_cocompact.mp (esc.eventually (eventually_ge_atTop ((n:ℝ)+2)))
  have fc:HasCompactSupport f:=by
    apply hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ hK.isClosed)
    intro q mem
    by_contra h
    exact mem (zero (u q) (off h))
  let A:=tangentSectionAction (I:=𝓘(ℝ,ℂ)) V f
  have ai:Integrable A μ:=(tangentSectionAction_contMDiff V sf).continuous.integrable_of_hasCompactSupport
    (fc.of_isClosed_subset (isClosed_tsupport _) (tsupport_tangentSectionAction_subset_right V f))
  have wi:∀q,0≤W q:=normGradSqFun_nonneg g u
  have ac(q:M):A q=deriv F (u q)*W q:=by
    have du:=sm.mdifferentiableAt (x:=q) (by simp)
    have dF:HasDerivAt F (deriv F (u q)) (u q):=(sF.differentiable (by simp) _).hasDerivAt
    have chain:=(dF.hasFDerivAt.hasMFDerivAt.comp q du.hasMFDerivAt).mfderiv
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (F ∘ u) q (gradFun g u q)=_
    rw [chain]
    let L : ℂ→L[ℝ]ℝ:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u q
    let v : ℂ:=gradFun g u q
    change L v*deriv F (u q)=_
    have e : L v=W q:=(inner_gradFun g u q (gradFun g u q)).symm
    rw [e,mul_comm]
  have nn(q:M):0≤ -A q:=by rw [ac,←neg_mul];exact mul_nonneg (neg _) (wi _)
  let E:Set M:={q|(n:ℝ)≤u q ∧ u q<(n:ℝ)+1}
  have em:MeasurableSet E:=(measurableSet_le measurable_const sm.continuous.measurable).inter (measurableSet_lt sm.continuous.measurable measurable_const)
  have sub:(∫⁻q in E,ENNReal.ofReal (W q) ∂μ)≤∫⁻q,ENNReal.ofReal (-A q) ∂μ:=by
    refine (setLIntegral_mono' em (g:=fun q=>ENNReal.ofReal (-A q)) (fun q h=>?_)).trans (setLIntegral_le_lintegral _ _)
    rw [ac,←neg_mul,one _ h.1 h.2,one_mul]
  have act:(∫q,-A q ∂μ)=∫q,f q*D q ∂μ:=by
    rw [integral_neg];exact (compact_multiplier_gradient_test g sf sm fc).symm
  have lhs:Integrable (fun q=>f q*D q) μ:=((sf.continuous).mul (divergence_g_contMDiff g V).continuous).integrable_of_hasCompactSupport fc.mul_right
  have bd(q:M):f q*D q≤B*|D q|:=calc
    _ ≤ f q*|D q|:=mul_le_mul_of_nonneg_left (le_abs_self _) (bound _).1
    _ ≤ B*|D q|:=mul_le_mul_of_nonneg_right (bound _).2 (abs_nonneg _)
  rw [←ofReal_integral_eq_lintegral_ofReal (f:=fun q=>-A q) ai.neg (.of_forall nn),act] at sub
  apply sub.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [←integral_const_mul]
  exact integral_mono lhs (mass.abs.const_mul B) bd

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_integrable_laplacian_controls_shell_energy
