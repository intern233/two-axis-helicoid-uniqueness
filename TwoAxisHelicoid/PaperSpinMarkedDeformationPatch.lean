import TwoAxisHelicoid.PaperSpinBeltramiChartTransitions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology DifferentialGeometry.Analysis
open scoped ComplexConjugate ContDiff

def spinMarkedPathCoefficient (R : ℂ → ℂ) (x : ℝ × ℂ) : ℂ :=
  (x.1 : ℂ) * spinMarkedDilatation (fderiv ℝ R x.2)

theorem spinMarkedDilatation_post (L : SpinPlaneEnd) {v : ℂ} (hv : v≠0) :
    spinMarkedDilatation ((spinComplexScalar v).comp L) = spinMarkedDilatation L := by
  have he : (spinComplexScalar v).comp L = v • L := by ext; rfl
  rw [he,spinMarkedDilatation,complexLinearPart_smul,complexAntilinearPart_smul,spinMarkedDilatation]
  by_cases hl : complexLinearPart L=0
  · simp [hl]
  field_simp

theorem spinMarkedDilatation_pre (L : SpinPlaneEnd) (s : ℂ) :
    s*spinMarkedDilatation (L.comp (spinComplexScalar s)) = conj s*spinMarkedDilatation L := by
  have h := spinMarked_coordinate_covariance L (u:=s) (v:=1) one_ne_zero
  rwa [spinMarkedDilatation_post _ one_ne_zero] at h

theorem spinMarkedPathCoefficient_overlap {R R' h g : ℂ → ℂ} {z s v : ℂ} (t : ℝ)
    (dh : HasDerivAt h s z) (dg : HasDerivAt g v (R z)) (hv : v≠0)
    (dR : DifferentiableAt ℝ R z) (dR' : DifferentiableAt ℝ R' (h z))
    (he : g ∘ R =ᶠ[𝓝 z] R' ∘ h) :
    spinMarkedPathCoefficient R' (t,h z) * conj s = spinMarkedPathCoefficient R (t,z) * s := by
  have hL := he.fderiv_eq (𝕜:=ℝ)
  rw [(dg.complexToReal_fderiv.comp z dR.hasFDerivAt).fderiv,(dR'.hasFDerivAt.comp z dh.complexToReal_fderiv).fderiv] at hL
  have hC := congrArg spinMarkedDilatation hL
  change spinMarkedDilatation ((spinComplexScalar v).comp (fderiv ℝ R z)) =
    spinMarkedDilatation ((fderiv ℝ R' (h z)).comp (spinComplexScalar s)) at hC
  rw [spinMarkedDilatation_post _ hv] at hC
  have hm := spinMarkedDilatation_pre (fderiv ℝ R' (h z)) s
  rw [←hC] at hm
  change ((t:ℂ)*spinMarkedDilatation (fderiv ℝ R' (h z)))*conj s = ((t:ℂ)*spinMarkedDilatation (fderiv ℝ R z))*s
  linear_combination - (t:ℂ)*hm

theorem spinMarkedPath_patch {R : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (h0 : 0∈V)
    (hR : ContDiffOn ℝ ∞ R V) (hpos : ∀ z ∈ V,0<(conj (fderiv ℝ R z 1) * fderiv ℝ R z Complex.I).im)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : Nonempty (SpinLocalBeltramiFamily (spinMarkedPathCoefficient R) p) := by
  let S := (Prod.snd : ℝ × ℂ → ℂ) ⁻¹' V
  have hS : IsOpen S := hV.preimage continuous_snd
  have hL := (contDiffOn_infty_iff_fderiv_of_isOpen hV).mp hR |>.2
  have hd := spinMarkedDilatation_smooth hL hpos
  have hs : ContDiffOn ℝ ∞ (spinMarkedPathCoefficient R) S :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul (hd.comp contDiffOn_snd (fun _ hz=>hz))
  apply spinLocalBeltramiFamily_of_arbitrary_smooth_germ hS (show (p,(0:ℂ))∈S from h0) hs
  change ‖(p:ℂ)*spinMarkedDilatation (fderiv ℝ R 0)‖ < 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans_lt (spinMarkedDilatation_norm_lt_one (hpos 0 h0))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarkedPathCoefficient_overlap
#print axioms TwoAxisHelicoid.Paper.spinMarkedPath_patch
