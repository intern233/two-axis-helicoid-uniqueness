import TwoAxisHelicoid.PaperEveryFiniteHolomorphicHeightWithExhaustedRealStripsReachesAllComplexDisks
import TwoAxisHelicoid.PaperAProperHarmonicConformalEuclideanWindowCannotOmitAnAffineHalfspace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace Manifold ContDiff ComplexOrder

/-- On any proper finite-width conformal minimal window the actual
holomorphic completion of a physical affine height reaches *each*
complex disk, with no a priori control of its conjugate and no
symmetry or embeddedness requirement on the physical window. -/
theorem a_proper_conformal_harmonic_Euclidean_window_has_dense_genuine_complex_height
    {a:ℝ}(ap:0<a)(X:ℂ→E3)
    (harm:∀z:ℂ,z.re∈Ioc (0:ℝ) a→z.im∈Icc (-a) a→HarmonicAt X z)
    (conf:∀z:ℂ,z.re∈Ioc (0:ℝ) a→z.im∈Icc (-a) a→inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (escape:∀B:ℝ,∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<a→z.im∈Ioo (-a) a→B<‖X z‖)
    (U:E3≃ₗᵢ[ℝ]E3)(v:E3)(H:ℂ→ℂ)
    (an:∀z:ℂ,z.re∈Ioc (0:ℝ) a→z.im∈Icc (-a) a→AnalyticAt ℂ H z)
    (realHeight:∀z:ℂ,z.re∈Ioc (0:ℝ) a→z.im∈Icc (-a) a→(H z).re=(U (X z)-v) 2)
    (w:ℂ){k:ℝ}(kp:0<k):
    ∃z:ℂ,z.re∈Ioc (0:ℝ) a ∧ z.im∈Icc (-a) a ∧ ‖H z-w‖<k:=by
  let Y:=fun z=>U (X z)-v
  let C (i:Fin 3):=fun z=>Y z i
  let d:=fun z=>C 0 z*C 0 z+C 1 z*C 1 z
  have rad(z:ℂ):‖Y z‖^2=d z+(C 2 z)^2:=by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    simp [C,d,dotProduct,Fin.sum_univ_three,pow_two]
  have escapeY(B:ℝ):∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<a→z.im∈Ioo (-a) a→B<‖Y z‖:=by
    obtain ⟨δ,dp,many⟩:=escape (B+‖v‖)
    refine ⟨δ,dp,?_⟩
    intro z zr za zi
    have tri:=norm_sub_norm_le (U (X z)) v
    rw [U.norm_map] at tri
    exact (lt_sub_iff_add_lt.mpr (many z zr za zi)).trans_le tri
  apply a_finite_holomorphic_height_with_exhausted_real_strips_reaches_every_complex_disk ap H an _ w kp
  intro T tp
  let Q:=fun z=>Real.log (d z)-2*(C 2 z*C 2 z)
  have large(B:ℝ):∃δ>0,∀z:ℂ,z.re∈Ioo (0:ℝ) δ→z.re<a→z.im∈Ioo (-a) a→|(H z).re|<T→B<d z:=by
    obtain ⟨δ,dp,many⟩:=escapeY (|B|+T^2+2)
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    have hh:|C 2 z|<T:=by rwa [realHeight z ⟨zr.1,za.le⟩ (Ioo_subset_Icc_self zi)] at small
    have ss:(C 2 z)^2<T^2:=sq_lt_sq.mpr (by simpa only [abs_of_pos tp] using hh)
    have far:=many z zr za zi
    have big:1≤‖Y z‖:=by linarith only [far,abs_nonneg B,sq_nonneg T]
    nlinarith only [rad z,ss,far,le_abs_self B,mul_nonneg (norm_nonneg (Y z)) (sub_nonneg.mpr big)]
  refine ⟨Q,?_,?_⟩
  · intro B
    obtain ⟨δ,dp,wide⟩:=large (Real.exp (B+2*T^2))
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    have big:=wide z zr za zi small
    have logged: B+2*T^2<Real.log (d z):=(Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans big)).mpr big
    have hh:|C 2 z|<T:=by rwa [realHeight z ⟨zr.1,za.le⟩ (Ioo_subset_Icc_self zi)] at small
    have ss:(C 2 z)^2<T^2:=sq_lt_sq.mpr (by simpa only [abs_of_pos tp] using hh)
    dsimp only [Q];nlinarith only [logged,ss]
  · obtain ⟨δ,dp,wide⟩:=large 1
    refine ⟨δ,dp,?_⟩
    intro z zr za zi small
    have full:=Ioo_subset_Icc_self zi
    have right:z.re∈Ioc (0:ℝ) a:=⟨zr.1,za.le⟩
    have ha:=harm z right full
    have hu:HarmonicAt Y z:=(ha.comp_CLM U.toContinuousLinearEquiv.toContinuousLinearMap).sub (harmonicAt_const v)
    have dd:fderiv ℝ Y z=U.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ X z):=
      ((U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z (ha.1.differentiableAt (by norm_num)).hasFDerivAt).sub_const v).fderiv
    have iso:inner ℝ (fderiv ℝ Y z 1) (fderiv ℝ Y z I)=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖:=by
      rw [dd]
      change inner ℝ (U (fderiv ℝ X z 1)) (U (fderiv ℝ X z I))=0 ∧ ‖U (fderiv ℝ X z 1)‖=‖U (fderiv ℝ X z I)‖
      simpa only [U.inner_map_map,U.norm_map] using conf z right full
    obtain ⟨hy,⟨lengths,orth⟩⟩:=euclidean_coordinate_data_of_harmonic_conformal hu iso
    change (∑ i:Fin 3,(planePartial 1 (C i) z)^2)=(∑i:Fin 3,(planePartial I (C i) z)^2) at lengths
    change (∑ i:Fin 3,planePartial 1 (C i) z*planePartial I (C i) z)=0 at orth
    simp only [Fin.sum_univ_three] at lengths orth
    obtain ⟨smooth,lap⟩:=conformal_ckmr_laplacian_le_neg_height_energy (hy 0) (hy 1) (hy 2) lengths orth (wide z zr za zi small).le
    refine ⟨smooth,lap.trans ?_⟩
    nlinarith only [sq_nonneg (planePartial 1 (C 2) z),sq_nonneg (planePartial I (C 2) z)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_proper_conformal_harmonic_Euclidean_window_has_dense_genuine_complex_height
