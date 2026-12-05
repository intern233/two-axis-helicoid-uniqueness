import TwoAxisHelicoid.PaperTheDominantHorizontalDifferentialOfAnActualMinimalGraphHasAnExplicitComplexFormulaWhoseInverseIsTheNormalizedFiniteGaussHorizontalDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Matrix
open scoped Topology RealInnerProductSpace ComplexConjugate ContDiff
theorem dominantHorizontalGraphForm_on_the_finite_gauss_developed_horizontal_differential (p w:ℂ):
    dominantHorizontalGraphForm p ((conj w-w*(utsMgGauss p)^2)/2)=conj w/2:=by
  let A:=horizontalGraphAreaFactor p
  have ap:0<A:=zero_lt_one.trans_le (horizontalGraphAreaFactor_ge_one p)
  have bp:0<A+1:=by linarith
  have bn:(A:ℂ)+1≠0:=by exact_mod_cast bp.ne'
  have sq:A^2=1+normSq p:=by
    change Real.sqrt (1+‖p‖^2)^2=_
    rw [Real.sq_sqrt (by positivity),Complex.normSq_eq_norm_sq]
  have pnorm:p*conj p=(A:ℂ)^2-1:=by
    rw [Complex.mul_conj,eq_sub_iff_add_eq]
    exact_mod_cast (by linarith only [sq] : normSq p+1=A^2)
  have gauss:utsMgGauss p=p/((A:ℂ)+1):=by
    simp only [utsMgGauss,A,horizontalGraphAreaFactor,Complex.normSq_eq_norm_sq,Complex.ofReal_add,Complex.ofReal_one,add_comm (1:ℂ)]
  apply mul_left_cancel₀ (show (4:ℂ)*(A:ℂ)≠0 from mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ap.ne'))
  rw [show (4:ℂ)*(A:ℂ)*(dominantHorizontalGraphForm p ((conj w-w*(utsMgGauss p)^2)/2))=_ from dominantHorizontalGraphForm_complex_formula p _,gauss]
  change ((A:ℂ)+1)^2*((conj w-w*(p/((A:ℂ)+1))^2)/2)+p^2*conj ((conj w-w*(p/((A:ℂ)+1))^2)/2)=_
  simp only [map_div₀,map_sub,map_mul,map_pow,map_add,Complex.conj_ofReal,map_one,Complex.conj_conj,map_ofNat]
  calc
    _=((((A:ℂ)+1)^4-(p*conj p)^2)*conj w)/(2*((A:ℂ)+1)^2):=by field_simp [bn];ring
    _=4*(A:ℂ)*(conj w/2):=by rw [pnorm];field_simp [bn];ring

/-- The finite Gauss coordinate chart is orientation reversing in the
Cartesian projection. Its horizontal derivative is computed from the same
Weierstrass differential that determines the actual height. -/
theorem a_developed_finite_gauss_minimal_graph_has_the_explicit_physical_horizontal_derivative
    {u:ℂ→ℝ}{φ:ℂ→ℂ}{g z:ℂ}
    (data:HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) z):
    ∀v:ℂ,fderiv ℝ φ z v=(conj v-v*g^2)/2:=by
  let L:(Fin 3→ℝ)→L[ℝ]ℂ:=equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))
  have ident:φ=L ∘ (euclideanGraph u ∘ φ):=by funext v;rfl
  have d:HasFDerivAt φ (L.comp (nullRealDerivative (finiteGaussTriple g 1))) z:=ident ▸ L.hasFDerivAt.comp z data
  intro v
  rw [d.fderiv]
  apply Complex.ext
  · change (v*finiteGaussTriple g 1 0).re=_
    simp only [finiteGaussTriple,Matrix.cons_val_zero,mul_one,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.one_im,Complex.sub_im,Complex.conj_re]
    ring
  · change (v*finiteGaussTriple g 1 1).re=_
    simp only [finiteGaussTriple,Matrix.cons_val_one,Matrix.cons_val_zero,mul_one,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,Complex.conj_im]
    ring

theorem the_actual_dominant_horizontal_form_on_a_developed_graph_of_small_slope_is_conjugation_over_two
    {u:ℂ→ℝ}{φ:ℂ→ℂ}{g z:ℂ}(hu:DifferentiableAt ℝ u (φ z))(hφ:DifferentiableAt ℝ φ z)
    (data:HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple g 1)) z)
    (bound:‖g‖≤6)(small:‖utsMgGrad u (φ z)‖≤1/3):
    g=utsMgGauss (utsMgGrad u (φ z)) ∧ ∀v:ℂ,
      dominantHorizontalGraphForm (utsMgGrad u (φ z)) (fderiv ℝ φ z v)=conj v/2:=by
  have eq:=uts_mg_gauss_value (uts_mg_conformal_relation hu hφ data) bound small
  refine ⟨eq,?_⟩
  intro v
  rw [a_developed_finite_gauss_minimal_graph_has_the_explicit_physical_horizontal_derivative data,eq]
  exact dominantHorizontalGraphForm_on_the_finite_gauss_developed_horizontal_differential _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dominantHorizontalGraphForm_on_the_finite_gauss_developed_horizontal_differential
#print axioms TwoAxisHelicoid.Paper.a_developed_finite_gauss_minimal_graph_has_the_explicit_physical_horizontal_derivative
#print axioms TwoAxisHelicoid.Paper.the_actual_dominant_horizontal_form_on_a_developed_graph_of_small_slope_is_conjugation_over_two
