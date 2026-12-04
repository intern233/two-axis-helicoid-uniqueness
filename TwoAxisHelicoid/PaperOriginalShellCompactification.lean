import TwoAxisHelicoid.PaperOriginalDirichletCompactification
import TwoAxisHelicoid.PaperExhaustionShellEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold RealInnerProductSpace TwoAxisHelicoid.PlateauOperators ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem normGradSq_scalar_comp {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (u:M→ℝ) (F:ℝ→ℝ) {p:M}
    (du:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u p) {a:ℝ} (d:HasDerivAt F a (u p)):
    normGradSqFun g (F ∘ u) p=a^2*normGradSqFun g u p:=by
  let D:ℂ→L[ℝ]ℝ:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) u p
  let DF:ℂ→L[ℝ]ℝ:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (F ∘ u) p
  have chain(v:ℂ):DF v=a*D v:=by
    have eq:=(d.hasFDerivAt.hasMFDerivAt.comp p du.hasMFDerivAt).mfderiv
    have cv:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L v) eq
    change DF v=D v*a at cv
    exact cv.trans (mul_comm _ _)
  have gr:gradFun g (F ∘ u) p=a • gradFun g u p:=by
    apply (metricFlatEquiv g p).injective
    ext v
    rw [metricFlatEquiv_apply,metricFlatEquiv_apply,inner_gradFun,map_smul,
      smul_apply,smul_eq_mul,inner_gradFun]
    exact chain v
  change g.inner p (gradFun g (F ∘ u) p) (gradFun g (F ∘ u) p)=_
  rw [gr,g.metric_inner_smul_self];rfl

theorem paper_construction_2_9_part_2_of_shell_energies (s:PaperSurface) {M:Set E3} (hs:s.image=M)
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (u:s.carrier→ℝ) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u) (pos:∀q,0≤u q) (esc:Tendsto u (cocompact s.carrier) atTop)
    {C:ℝ} (shell:∀n:ℕ,(∫⁻q in {q|(n:ℝ)≤u q ∧ u q<(n:ℝ)+1},
      ENNReal.ofReal (normGradSqFun s.physicalInducedMetric u q) ∂s.physicalRiemannianArea)≤ENNReal.ofReal C):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let t(q:s.carrier):=1+u q
  have tp(q:s.carrier):0<t q:=by dsimp [t];linarith [pos q]
  have st:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ t:=contMDiff_const.add sm
  let f(q:s.carrier):=Real.log (t q)
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f:=fun q=>(analyticAt_log (tp q)).contDiffAt.contMDiffAt.comp q (st q)
  have et:Tendsto t (cocompact s.carrier) atTop:=Filter.tendsto_atTop.mpr (fun B=>by
    filter_upwards [esc.eventually (eventually_ge_atTop B)] with q h
    change B≤1+u q;linarith)
  apply paper_construction_2_9_part_2_of_finite_intrinsic_dirichlet_energy s hs normal hS f sf (Real.tendsto_log_atTop.comp et)
  have fin:=finite_logarithmic_exhaustion_energy_of_shell_masses s.physicalRiemannianArea u
    (normGradSqFun s.physicalInducedMetric u) sm.continuous.measurable
    (normGradSqFun_continuous s.physicalInducedMetric sm).measurable pos (normGradSqFun_nonneg _ _) shell
  apply fin.congr
  filter_upwards with q
  have plus:HasDerivAt (fun x:ℝ=>1+x) 1 (u q):=by simpa using (hasDerivAt_id (u q)).const_add 1
  have dl:HasDerivAt (fun x:ℝ=>Real.log (1+x)) (t q)⁻¹ (u q):=by
    have h:HasDerivAt (fun x:ℝ=>1+x) 1 (u q):=plus
    simpa only [one_div,mul_one] using h.log (by linarith [pos q])
  have eq:=normGradSq_scalar_comp s.physicalInducedMetric u _ (sm.mdifferentiableAt (by simp)) dl
  change _=normGradSqFun s.physicalInducedMetric ((fun x:ℝ=>Real.log (1+x)) ∘ u) q
  rw [eq];simp only [t,div_eq_mul_inv,inv_pow,mul_comm]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_shell_energies
