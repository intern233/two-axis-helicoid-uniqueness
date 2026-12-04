import TwoAxisHelicoid.PaperCompactUniformTestIntegrals
import TwoAxisHelicoid.PaperUniformJetPostcomposition
import TwoAxisHelicoid.CoefficientCurvatureContinuity

import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology MeasureTheory Matrix
open DifferentialGeometry.Analysis
open scoped Topology ContDiff BigOperators

abbrev SeparatorBilin:=ℂ→L[ℝ]ℂ→L[ℝ]ℝ
abbrev SeparatorMetricJet:=SeparatorBilin × MatJet ℂ (Module.finrank ℝ ℂ)
abbrev SeparatorJacobiTestData:=SeparatorMetricJet × (ℝ × (ℂ→L[ℝ]ℝ))

def separatorPhysicalMetricJet (b:ℂ→SeparatorBilin) (z:ℂ):SeparatorMetricJet:=(b z,jet2 (coefficientGram b) z)

def separatorBilinDet (B:SeparatorBilin):ℝ:=B 1 1*B I I-(B 1 I)^2

private def jetAdmissible:Set SeparatorJacobiTestData:={q|separatorBilinDet q.1.1≠0 ∧ (Matrix.of q.1.2.1).det≠0}

private def jetDensity (q:SeparatorJacobiTestData):ℝ:=
  let b:=q.1.1
  let d:=separatorBilinDet b
  let u:=q.2.1
  let du:=q.2.2
  (∑ i:Fin 2,∑ j:Fin 2,((!![b I I,-b 1 I;-b 1 I,b 1 1]) i j/d*Real.sqrt d)*
      du (![1,I] i)*du (![1,I] j))-
    ((-2*(jetRm04 q.1.2 1 I I 1/d))*Real.sqrt d)*u*u

private theorem jetDetContinuous : Continuous (fun q:SeparatorJacobiTestData=>separatorBilinDet q.1.1):=by
  unfold separatorBilinDet
  fun_prop
private theorem jetGramDetContinuous : Continuous (fun q:SeparatorJacobiTestData=>(Matrix.of q.1.2.1).det):=by
  apply Continuous.matrix_det
  exact continuous_fst.snd.fst
private theorem jetAdmissible_open:IsOpen jetAdmissible:=
  (isOpen_ne_fun jetDetContinuous continuous_const).inter (isOpen_ne_fun jetGramDetContinuous continuous_const)

private theorem jetDensity_continuous:ContinuousOn jetDensity jetAdmissible:=by
  intro q hq
  have det:=jetDetContinuous.continuousAt (x:=q)
  have k:ContinuousAt (fun t:SeparatorJacobiTestData=>jetRm04 t.1.2 1 I I 1) q:=
    (curvature_jet_smooth_at hq.2 1 I I 1).continuousAt.comp (f:=fun t:SeparatorJacobiTestData=>t.1.2) (x:=q) (show ContinuousAt (fun t:SeparatorJacobiTestData=>t.1.2) q from continuous_fst.snd.continuousAt)
  have num(i j:Fin 2):ContinuousAt (fun t:SeparatorJacobiTestData=>
    (!![t.1.1 I I,-t.1.1 1 I;-t.1.1 1 I,t.1.1 1 1]) i j) q:=by
    fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
  have du(i:Fin 2):ContinuousAt (fun w:SeparatorJacobiTestData=>w.2.2 (![1,I] i)) q:=by fun_prop
  have val:ContinuousAt (fun w:SeparatorJacobiTestData=>w.2.1) q:=by fun_prop
  have atD:ContinuousAt jetDensity q:=by
    apply ContinuousAt.sub
    · exact tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>
        ((((num i j).div det hq.1).mul det.sqrt).mul (du i)).mul (du j)))
    · exact (((continuousAt_const.mul (k.div det hq.1)).mul det.sqrt).mul val).mul val
  exact atD.continuousWithinAt

/-- Along any filter the full coordinate Jacobi energies converge on
each fixed compact test when the genuine two-jets of the metrics
converge uniformly to a positive metric and the densities are integrable. -/
theorem separator_jacobi_test_energy_tendsto_of_compact_metric_jets
    {ι:Type*} (l:Filter ι) {B:ι→ℂ→SeparatorBilin} {b:ℂ→SeparatorBilin}
    {u:ℂ→ℝ} (smooth:ContDiff ℝ ∞ u) (compact:HasCompactSupport u)
    (jets:TendstoUniformlyOn (fun j=>separatorPhysicalMetricJet (B j)) (separatorPhysicalMetricJet b) l (tsupport u))
    (cj:ContinuousOn (separatorPhysicalMetricJet b) (tsupport u))
    (symm:∀ z v w,b z v w=b z w v) (positive:∀ z v,v≠0 → 0<b z v v)
    (each:∀ᶠ j in l,ContinuousOn (separatorPhysicalMetricJet (B j)) (tsupport u) ∧
      ∀ z∈tsupport u,separatorBilinDet (B j z)≠0 ∧ (Matrix.of (coefficientGram (B j) z)).det≠0) :
    Tendsto (fun j=>planarMetricJacobiEnergy (B j) (fun z=> -2*coefficientSectional (B j) z 1 I) u) l
      (𝓝 (planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u)) := by
  let D:=fun (f:ℂ→SeparatorBilin) (z:ℂ)=>(separatorPhysicalMetricJet f z,(u z,fderiv ℝ u z))
  have ctest:Continuous (fun z=>(u z,fderiv ℝ u z)):=smooth.continuous.prodMk (smooth.continuous_fderiv (by simp))
  have good:MapsTo (D b) (tsupport u) jetAdmissible:=fun z _=>⟨(planarMetricDeterminant_positive symm positive z).ne',
    positive_coefficientGram_determinant_ne_zero (positive z)⟩
  have fixed:TendstoUniformlyOn (fun _:ι=>fun z=>(u z,fderiv ℝ u z)) (fun z=>(u z,fderiv ℝ u z)) l (tsupport u):=by
    intro r hr
    exact Filter.Eventually.of_forall (fun _ x _=>refl_mem_uniformity hr)
  have joint:TendstoUniformlyOn (fun j=>D (B j)) (D b) l (tsupport u):=same_filter_uniform_product jets fixed
  have conv:=compact_uniform_postcomposition_at_limit_jets l compact.isCompact joint (cj.prodMk ctest.continuousOn)
    jetDensity (fun x hx=>jetDensity_continuous.continuousAt (jetAdmissible_open.mem_nhds (good hx)))
  have eq(f:ℂ→SeparatorBilin):planarMetricJacobiEnergy f (fun z=> -2*coefficientSectional f z 1 I) u=
      ∫ z in tsupport u,jetDensity (D f z):=
    coordinate_energy_restrict_support _ _ _ _ (isClosed_tsupport _).measurableSet (Subset.rfl)
  simp_rw [eq]
  apply test_set_integrals_tendsto_of_uniform_convergence compact.isCompact.measure_lt_top l
    ((jetDensity_continuous.comp (cj.prodMk ctest.continuousOn) good).integrableOn_compact compact.isCompact) _ conv
  filter_upwards [each] with j ok
  exact (jetDensity_continuous.comp (ok.1.prodMk ctest.continuousOn) (fun z hz=>ok.2 z hz)).integrableOn_compact compact.isCompact

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separator_jacobi_test_energy_tendsto_of_compact_metric_jets
