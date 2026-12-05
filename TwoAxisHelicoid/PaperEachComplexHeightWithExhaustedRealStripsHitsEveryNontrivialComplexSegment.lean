import TwoAxisHelicoid.PaperTheComplementOfAClosedSegmentHasABoundedNonzeroInverseJoukowskiCoordinate
import TwoAxisHelicoid.PaperAnEverywhereNonzeroBoundedHolomorphicTestCannotHaveAllPositiveSuperlevelsInExhaustedStrips
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff ComplexOrder

/-- Each genuine nontrivial segment in the complex height plane meets
the actual image of the finite ideal rectangle. In particular, the
real height can be fixed exactly while its conjugate approximates
any prescribed real number. -/
theorem a_holomorphic_height_with_exhausted_real_strips_hits_every_nontrivial_complex_segment
    {A:ℝ}(ap:0<A)(H:ℂ→ℂ)
    (an:∀z:ℂ,z.re∈Ioc (0:ℝ) A→z.im∈Icc (-A) A→AnalyticAt ℂ H z)
    (slabs:∀T>0,∃F:ℂ→ℝ,(∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→B≤F z) ∧
      ∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<A→z.im∈Ioo (-A) A→|(H z).re|<T→AnalyticAt ℝ F z ∧ (Δ F) z≤0)
    (a b:ℂ)(bn:b≠0):
    ∃z:ℂ,z.re∈Ioc (0:ℝ) A ∧ z.im∈Icc (-A) A ∧ ∃v∈Icc (-1:ℝ) 1,H z=a+b*(v:ℂ):=by
  by_contra omitted
  let f:=fun z:ℂ=>(H z-a)/b
  have formula(z:ℂ):H z=a+b*f z:=by dsimp only [f];field_simp;ring
  have outside(z:ℂ)(xr:z.re∈Ioc (0:ℝ) A)(yi:z.im∈Icc (-A) A):¬((f z).im=0 ∧ (f z).re∈Icc (-1:ℝ) 1):=by
    rintro ⟨real,between⟩
    have eq:f z=((f z).re:ℂ):=Complex.ext rfl (by simpa only [ofReal_im] using real)
    exact omitted ⟨z,xr,yi,(f z).re,between,(formula z).trans (congrArg (fun w=>a+b*w) eq)⟩
  obtain ⟨g,law⟩:=the_exterior_of_a_closed_complex_interval_has_a_bounded_nonzero_inverse_joukowski_coordinate
  let G:=fun z:ℂ=>g (f z)
  apply an_everywhere_nonzero_bounded_holomorphic_test_cannot_have_all_its_positive_superlevels_in_exhausted_height_strips
    ap H slabs G 1
  · intro z xr yi
    have fa:AnalyticAt ℂ f z:=((an z xr yi).sub analyticAt_const).div analyticAt_const bn
    exact (law _ (outside z xr yi)).1.comp fa
  · exact fun z xr yi=>(law _ (outside z xr yi)).2.1
  · exact fun z xr yi=>(law _ (outside z xr yi)).2.2.1
  · intro e ep
    refine ⟨‖a‖+‖b‖*e⁻¹+1,by positivity,?_⟩
    intro z xr yi large
    obtain ⟨_,_,small,ident⟩:=law _ (outside z xr yi)
    change e<‖g (f z)‖ at large
    have prod:=congrArg norm ident
    simp only [norm_mul,Complex.norm_ofNat] at prod
    have bnd:=norm_add_le (1:ℂ) ((g (f z))^2)
    rw [norm_one,norm_pow] at bnd
    have low:‖f z‖*e≤1:=by
      nlinarith only [prod,bnd,mul_nonneg (norm_nonneg (f z)) (sub_nonneg.mpr large.le),
        mul_nonneg (sub_nonneg.mpr small) (add_nonneg (norm_nonneg (g (f z))) zero_le_one)]
    have mag:‖f z‖≤e⁻¹:=by rw [←one_div,le_div_iff₀ ep];exact low
    have phys:‖H z‖≤‖a‖+‖b‖*‖f z‖:=by
      calc ‖H z‖=‖a+b*f z‖:=congrArg norm (formula z)
           _≤‖a‖+‖b*f z‖:=norm_add_le _ _
           _=_:=by rw [norm_mul]
    have bound:=mul_le_mul_of_nonneg_left mag (norm_nonneg b)
    linarith only [Complex.abs_re_le_norm (H z),bound,phys]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_height_with_exhausted_real_strips_hits_every_nontrivial_complex_segment
