import TwoAxisHelicoid.PaperPhysicalSprayCoordinates
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Geodesic.Equation.MetricSpray
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology DifferentialGeometry
open scoped ContDiff RealInnerProductSpace Topology

abbrev SprayPlaneForm := ℂ →L[ℝ] ℂ →L[ℝ] ℝ
private local instance : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (SprayPlaneForm) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (SprayPlaneForm) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (ℂ →L[ℝ] SprayPlaneForm) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (ℂ →L[ℝ] SprayPlaneForm) := ContinuousLinearMap.toNormedSpace

def chartEuclideanForm : SprayPlaneForm := (InnerProductSpace.toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

def chartConformalForm (s : ℂ → ℝ) (z : ℂ) : SprayPlaneForm := s z • chartEuclideanForm

def chartRaisedTerm (q : (ℝ × (ℂ →L[ℝ] SprayPlaneForm)) × ℂ) : ℂ :=
  q.1.1 • (InnerProductSpace.toDual ℝ ℂ).symm (MetricKoszul.koszulCovCLM q.1.2 q.2 q.2)

theorem chartRaisedTerm_smooth : ContDiff ℝ ∞ chartRaisedTerm := by
  let J := (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiff ℝ ∞ (fun q : (ℝ × (ℂ →L[ℝ] SprayPlaneForm)) × ℂ => q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hk := (MetricKoszul.koszulCovCLM (E := ℂ)).contDiff.comp hd
  exact (contDiff_fst.comp contDiff_fst).smul (J.contDiff.comp ((hk.clm_apply contDiff_snd).clm_apply contDiff_snd))

theorem chartRaisedTerm_eq [ContinuousDualEquiv ℂ] (s : ℂ→ℝ) (z v : ℂ) (p : 0<s z) :
    chartRaisedTerm (((s z)⁻¹,fderiv ℝ (chartConformalForm s) z),v) =
      MetricKoszul.raisedKoszulOp (chartConformalForm s z) (fderiv ℝ (chartConformalForm s) z) v v := by
  have co : IsCoercive (chartConformalForm s z) := by
    refine ⟨s z,p,fun u => ?_⟩
    change s z * ‖u‖ * ‖u‖ ≤ s z * inner ℝ u u
    rw [real_inner_self_eq_norm_sq]
    ring_nf
    exact le_rfl
  rw [MetricKoszul.raisedKoszulOp_eq co]
  apply co.bilin_injective
  rw [MetricKoszul.apply_koszul_vec]
  change s z • (InnerProductSpace.toDual ℝ ℂ) ((s z)⁻¹ • (InnerProductSpace.toDual ℝ ℂ).symm _) = _
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply,smul_inv_smul₀ p.ne']
  exact MetricKoszul.koszul_cov_clm_apply _ _ _

/-- Extend the conformal coordinate spray in the auxiliary normal coordinate. -/
def thickChartSpray (s : ℂ→ℝ) (q : (ℂ × ℝ) × (ℂ × ℝ)) : (ℂ × ℝ) × (ℂ × ℝ) :=
  (q.2,(-chartRaisedTerm (((s q.1.1)⁻¹, fderiv ℝ (chartConformalForm s) q.1.1),q.2.1),0))

theorem thickChartSpray_uniform_jets {ι : Type*} (s : ι→ℂ→ℝ) (q : ι → (ℂ × ℝ) × (ℂ × ℝ))
    (js : UniformSmoothJetsAt s (fun i => (q i).1.1))
    (jr : UniformSmoothJetsAt (fun i z => (s i z)⁻¹) (fun i => (q i).1.1))
    (b : ∃ B, ∀ i, ‖q i‖≤B) : UniformSmoothJetsAt (fun i => thickChartSpray (s i)) q := by
  obtain ⟨B,b⟩ := b
  let L := fun q : (ℂ × ℝ) × (ℂ × ℝ) => q.1.1
  let V := fun q : (ℂ × ℝ) × (ℂ × ℝ) => q.2.1
  have jL := UniformSmoothJetsAt.fixed L (contDiff_fst.comp contDiff_fst) b
  have jV := UniformSmoothJetsAt.fixed V (contDiff_fst.comp contDiff_snd) b
  have jf : UniformSmoothJetsAt (fun i => chartConformalForm (s i)) (fun i => (q i).1.1) :=
    js.postcomp (fun a : ℝ => a • chartEuclideanForm) (contDiff_id.smul contDiff_const)
  have jc := (((jr.comp (f := fun _ => L) jL).prodMk (jf.fderiv.comp (f := fun _ => L) jL)).prodMk jV).postcomp chartRaisedTerm chartRaisedTerm_smooth
  have ja := jc.postcomp (fun z : ℂ => (-z,(0:ℝ))) (contDiff_neg.prodMk contDiff_const)
  exact (UniformSmoothJetsAt.fixed Prod.snd contDiff_snd b).prodMk ja

#print axioms chartRaisedTerm_eq
#print axioms thickChartSpray_uniform_jets
end TwoAxisHelicoid.Paper

