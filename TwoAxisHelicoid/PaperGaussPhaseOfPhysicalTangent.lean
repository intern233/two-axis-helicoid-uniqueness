import TwoAxisHelicoid.WeierstrassLogGauss
import TwoAxisHelicoid.HolomorphicLocalWinding
import TwoAxisHelicoid.PaperPhysicalSlabRadius

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology

/-- The oriented horizontal velocity of a Weierstrass immersion when
only imaginary height varies is the Gauss phase rotated by minus π/2,
multiplied by a strictly positive real number. -/
theorem actual_height_level_gauss_phase {X : ℂ→Fin 3→ℝ} {z g : ℂ} (notzero : g≠0)
    (d : HasFDerivAt X (nullRealDerivative (weierstrassTriple g 1)) z) :
    ∃ c : ℝ,0<c ∧ fderiv ℝ (spatialGraphProjection 0 1 ∘ X) z I=c • ((-I)*g) := by
  let L := Complex.log g
  have expL : exp L=g := exp_log notzero
  let c := Real.cosh L.re/Real.exp L.re
  refine ⟨c,div_pos (Real.cosh_pos _) (Real.exp_pos _),?_⟩
  rw [((spatialGraphProjection 0 1).hasFDerivAt.comp z d).fderiv]
  change spatialGraphProjection 0 1 (nullRealDerivative (weierstrassTriple g 1) I)=_
  rw [←expL,(weierstrass_exp_real_tangents L).2]
  apply Complex.ext
  · change Real.cosh L.re*Real.sin L.im=_
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,Complex.neg_re,
      Complex.neg_im,I_re,I_im,exp_re,exp_im]
    dsimp only [c]
    field_simp
    ring
  · change (-Real.cosh L.re)*Real.cos L.im=_
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,Complex.neg_re,
      Complex.neg_im,I_re,I_im,exp_re,exp_im]
    dsimp only [c]
    field_simp
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_height_level_gauss_phase
