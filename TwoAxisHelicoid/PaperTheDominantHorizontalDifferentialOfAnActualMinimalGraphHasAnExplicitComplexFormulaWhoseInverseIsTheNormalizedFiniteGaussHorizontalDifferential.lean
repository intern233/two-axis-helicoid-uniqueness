import TwoAxisHelicoid.PaperTheHorizontalConjugateCoordinateErrorTensorOfAMinimalGraphIsQuadraticInItsSlopeAndItsDifferenceOnTwoActualSlopesIsLinearInTheirSeparationGradient
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff
/-- Dominant horizontal coordinate differential in the upward projection orientation. -/
def dominantHorizontalGraphForm(p:ℂ):ℂ→L[ℝ]ℂ:=
  ((1+(horizontalGraphAreaFactor p)⁻¹)/2 : ℝ) • ContinuousLinearMap.id ℝ ℂ+
    ((horizontalGraphAreaFactor p)⁻¹/2 : ℝ) • (innerSL ℝ p).smulRight p

theorem dominantHorizontalGraphForm_apply (p v:ℂ):
    dominantHorizontalGraphForm p v=v-horizontalGraphConjugateError p v:=by
  change ((1+(horizontalGraphAreaFactor p)⁻¹)/2 : ℝ) • v + ((horizontalGraphAreaFactor p)⁻¹/2 : ℝ) • (inner ℝ p v • p)=_
  unfold horizontalGraphConjugateError
  rw [smul_smul]
  module

theorem dominantHorizontalGraphForm_complex_formula (p v:ℂ):
    (4:ℂ)*(horizontalGraphAreaFactor p:ℂ)*(dominantHorizontalGraphForm p v)=
      ((horizontalGraphAreaFactor p:ℂ)+1)^2*v+p^2*conj v:=by
  let A:=horizontalGraphAreaFactor p
  have pos:0<A:=zero_lt_one.trans_le (horizontalGraphAreaFactor_ge_one p)
  have sq:A^2=1+p.re^2+p.im^2:=by
    change Real.sqrt (1+‖p‖^2)^2=_
    rw [Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply]
    ring
  change (4:ℂ)*(A:ℂ)*(((1+A⁻¹)/2 : ℝ) • v+(A⁻¹/2 : ℝ) • (inner ℝ p v • p))=((A:ℂ)+1)^2*v+p^2*conj v
  have dot:inner ℝ p v=p.re*v.re+p.im*v.im:=by rw [Complex.inner];simp [Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  rw [dot]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im,pow_two]
    field_simp [pos.ne']
    linear_combination (-2*A*v.re) * sq
  · simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofNat,Complex.im_ofNat,Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im,pow_two]
    field_simp [pos.ne']
    linear_combination (-2*A*v.im) * sq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dominantHorizontalGraphForm_apply
#print axioms TwoAxisHelicoid.Paper.dominantHorizontalGraphForm_complex_formula
