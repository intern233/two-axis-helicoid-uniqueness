import TwoAxisHelicoid.PaperEveryPhysicalOrthonormalTangentPlaneInAnOpenFiniteSlabSatisfiesTheCubicTwoPoleLogarithmicTraceEstimateWithOneUniformConstant
import TwoAxisHelicoid.PaperTheLaplacianOfEachTrueLogarithmicPoleRadiusOnAPhysicalHarmonicConformalDiskIsTwiceItsNormalProjectionDefect
import TwoAxisHelicoid.PaperExactAnalyticPlaneLaplacianOfTheTwoPoleCubicLogarithmicInterpolationOnAGenuineHarmonicHeightCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

theorem the_genuine_two_face_log_weight_is_analytic_and_subharmonic_on_every_physical_conformal_harmonic_disk
    {Z:ℂ→E3}{z:ℂ}(hm:HarmonicAt Z z)
    (iso:⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖)
    (inj:Injective (fderiv ℝ Z z))(p q n:E3)(nu:‖n‖=1)(W:ℝ)
    (width:W=⟪q-p,n⟫)(wp:0<W)(slab:⟪Z z-p,n⟫∈Ioo 0 W):
    let F:=twoFaceLogWeight p q n W (twoFaceConvexCorrection W ‖p-q‖) ∘ Z
    AnalyticAt ℝ F z ∧ 0≤(Δ F) z:=by
  intro F
  let k:=‖fderiv ℝ Z z 1‖
  have kp:0<k:=norm_pos_iff.mpr (fun h=>one_ne_zero (inj (h.trans (map_zero _).symm)))
  let a:=k⁻¹ • fderiv ℝ Z z 1
  let b:=k⁻¹ • fderiv ℝ Z z I
  have au:‖a‖=1:=by change ‖k⁻¹ • _‖=_;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr kp.le)];exact inv_mul_cancel₀ kp.ne'
  have bu:‖b‖=1:=by change ‖k⁻¹ • _‖=_;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr kp.le),←iso.2];exact inv_mul_cancel₀ kp.ne'
  have ab:⟪a,b⟫=0:=by dsimp only [a,b];rw [real_inner_smul_left,real_inner_smul_right,iso.1];ring
  have da:fderiv ℝ Z z 1=k • a:=by dsimp only [a];rw [smul_smul,mul_inv_cancel₀ kp.ne',one_smul]
  have db:fderiv ℝ Z z I=k • b:=by dsimp only [b];rw [smul_smul,mul_inv_cancel₀ kp.ne',one_smul]
  let T:=twoFaceTangentPart a b
  let v:=Z z-p; let w:=Z z-q; let r:=‖v‖; let s:=‖w‖
  let P:=‖v-T v‖/r^2; let Q:=‖w-T w‖/s^2
  let f:=fun t=>Real.log ‖Z t-p‖;let j:=fun t=>Real.log ‖Z t-q‖
  let u:=fun t=>⟪Z t-p,n⟫/W
  let g:=‖T n‖/W
  let V:=(r^2)⁻¹ • v;let J:=(s^2)⁻¹ • w
  let mix:=⟪T n,J-V⟫/W
  let C:=twoFaceConvexCorrection W ‖p-q‖
  have zp:Z z≠p:=by intro h;have h':=slab.1;rw [h,sub_self,inner_zero_left] at h';exact lt_irrefl _ h'
  have zq:Z z≠q:=by intro h;have h':=slab.2;rw [h,←width] at h';exact lt_irrefl _ h'
  have lf:(Δ f) z=2*k^2*P^2:=log_pole_laplacian_eq_two_times_tangent_projection_defect hm p zp au bu ab da db
  have lj:(Δ j) z=2*k^2*Q^2:=log_pole_laplacian_eq_two_times_tangent_projection_defect hm q zq au bu ab da db
  let H:=W⁻¹ • (innerSL ℝ n)
  have hup:u=H ∘ (fun t=>Z t-p):=by
    funext t
    change ⟪Z t-p,n⟫/W=W⁻¹*⟪n,Z t-p⟫
    rw [real_inner_comm n (Z t-p),div_eq_inv_mul]
  have hu:HarmonicAt u z:=by rw [hup];exact (hm.sub (harmonicAt_const p)).comp_CLM H
  have du (e:ℂ):planePartial e u z=⟪n,fderiv ℝ Z z e⟫/W:=by
    rw [hup];change fderiv ℝ _ z e=_
    rw [(H.hasFDerivAt.comp z ((hm.1.differentiableAt two_ne_zero).hasFDerivAt.sub_const p)).fderiv]
    change W⁻¹*⟪n,fderiv ℝ Z z e⟫=_
    rw [div_eq_inv_mul]
  have df (e:ℂ):planePartial e f z=⟪V,fderiv ℝ Z z e⟫:=translated_physical_log_radius_derivative hm p zp e
  have dj (e:ℂ):planePartial e j z=⟪J,fderiv ℝ Z z e⟫:=translated_physical_log_radius_derivative hm q zq e
  have se:(planePartial 1 u z)^2+(planePartial I u z)^2=k^2*g^2:=by
    rw [du,du,da,db,real_inner_smul_right n a k,real_inner_smul_right n b k]
    have gs:g^2=(⟪n,a⟫^2+⟪n,b⟫^2)/W^2:=by
      rw [show g^2=‖T n‖^2/W^2 from div_pow _ _ _,(twoFaceTangentPart_algebra au bu ab n n).2.1]
    rw [gs]
    ring
  have sm:planePartial 1 u z*(planePartial 1 j z-planePartial 1 f z)+
      planePartial I u z*(planePartial I j z-planePartial I f z)=k^2*mix:=by
    rw [du,du,dj,dj,df,df,da,db]
    simp only [real_inner_smul_right]
    dsimp only [mix,T]
    rw [(twoFaceTangentPart_algebra au bu ab n (J-V)).1,inner_sub_left,inner_sub_left]
    ring
  have af:AnalyticAt ℝ f z:=(a_translated_logarithmic_radius_is_analytic_subharmonic_on_every_physical_conformal_disk hm iso p zp).1
  have aj:AnalyticAt ℝ j z:=(a_translated_logarithmic_radius_is_analytic_subharmonic_on_every_physical_conformal_disk hm iso q zq).1
  obtain ⟨an,lap⟩:=exact_harmonic_height_cubic_log_interpolation_laplacian hu af aj C
  refine ⟨an,?_⟩
  change (Δ F) z=_ at lap
  rw [lap,lf,lj,sm,se]
  have bound:=cubic_two_face_weight_trace_nonnegative_on_every_true_orthonormal_tangent_plane (Z z) p q n a b nu au bu ab W width wp slab
  change 0≤(1-twoFaceBlend (u z))*(2*P^2)+twoFaceBlend (u z)*(2*Q^2)+2*(6*u z*(1-u z))*mix+(6-12*u z)*(j z-f z)*g^2+2*C*g^2 at bound
  have positive:=mul_nonneg (sq_nonneg k) bound
  linarith only [positive]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_two_face_log_weight_is_analytic_and_subharmonic_on_every_physical_conformal_harmonic_disk
