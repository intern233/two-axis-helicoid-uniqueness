import TwoAxisHelicoid.PaperAProperConformalMinimalCollarCannotStayInAnyHalfspaceAlongAnOpenIdealEdge
import TwoAxisHelicoid.PaperPuncturedHalfspaceLocalComparison
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- The affine image of a proper harmonic conformal collar has a point
of strictly negative third coordinate in every finite-width end window. -/
theorem proper_harmonic_conformal_Euclidean_window_meets_the_negative_height_halfspace
    {a:ℝ}(ap:0<a)(X:ℂ→E3)
    (harm:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a → HarmonicAt X z)
    (conf:∀z:ℂ,z.re∈Ioc (0:ℝ) a → z.im∈Icc (-a) a →
      inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (escape:∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → B<‖X z‖)
    (U:E3≃ₗᵢ[ℝ]E3)(v:E3):
    ∃z:ℂ,z.re∈Ioc (0:ℝ) a ∧ z.im∈Icc (-a) a ∧ (U (X z)-v) 2<0:=by
  by_contra! pos
  let Y:=fun z=>U (X z)-v
  let C (i:Fin 3):=fun z=>Y z i
  have escapeY(B:ℝ):∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ → z.re<a → z.im∈Ioo (-a) a → B<‖Y z‖:=by
    obtain ⟨δ,dp,many⟩:=escape (B+‖v‖);refine ⟨δ,dp,?_⟩
    intro z zr za zi
    have tri:=norm_sub_norm_le (U (X z)) v
    rw [U.norm_map] at tri
    exact (lt_sub_iff_add_lt.mpr (many z zr za zi)).trans_le tri
  apply a_proper_conformal_harmonic_window_cannot_have_nonnegative_height ap (C 0) (C 1) (C 2) _ _ pos
  · intro z zr zi
    have ha:=harm z zr zi
    have hu:HarmonicAt Y z:=(ha.comp_CLM U.toContinuousLinearEquiv.toContinuousLinearMap).sub (harmonicAt_const v)
    have dd:fderiv ℝ Y z=U.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ X z):=by
      exact ((U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z (ha.1.differentiableAt (by norm_num)).hasFDerivAt).sub_const v).fderiv
    have iso:inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖:=by
      rw [dd]
      change inner ℝ (U (fderiv ℝ X z 1)) (U (fderiv ℝ X z I))=0 ∧ ‖U (fderiv ℝ X z 1)‖=‖U (fderiv ℝ X z I)‖
      simpa only [U.inner_map_map,U.norm_map] using conf z zr zi
    obtain ⟨hy,⟨lengths,orth⟩⟩:=euclidean_coordinate_data_of_harmonic_conformal hu iso
    change (∑ i : Fin 3,(planePartial 1 (C i) z)^2)=(∑ i : Fin 3,(planePartial I (C i) z)^2) at lengths
    change (∑ i : Fin 3,planePartial 1 (C i) z * planePartial I (C i) z)=0 at orth
    simp only [Fin.sum_univ_three] at lengths orth
    exact ⟨hy 0,hy 1,hy 2,lengths,orth⟩
  · intro B
    obtain ⟨δ,dp,far⟩:=escapeY (|B|+1);refine ⟨δ,dp,?_⟩
    intro z zr za zi
    have e:‖Y z‖^2=C 0 z*C 0 z+C 1 z*C 1 z+C 2 z*C 2 z:=by
      rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
      simp [C,dotProduct,Fin.sum_univ_three]
    rw [←e]
    have h:=far z zr za zi
    nlinarith [abs_nonneg B,le_abs_self B,mul_self_le_mul_self (by positivity : 0≤|B|+1) h.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_harmonic_conformal_Euclidean_window_meets_the_negative_height_halfspace
