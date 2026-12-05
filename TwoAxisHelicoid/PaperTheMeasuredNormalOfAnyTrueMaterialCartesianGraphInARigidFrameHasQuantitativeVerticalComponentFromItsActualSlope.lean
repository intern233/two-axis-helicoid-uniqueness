import TwoAxisHelicoid.PaperAnOrthogonalOriginalCurvatureFrameIdentifiesPhysicalRadialVectorsAndTheTrueVerticalNormal
import TwoAxisHelicoid.PaperTiltOfTheActualUnitNormalInAnAnchoredLogGraphFrame
import TwoAxisHelicoid.GraphMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Metric Function InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- The true chosen normal on an actual Cartesian graph with slope at
most B in an orthogonal spatial frame has vertical component of absolute
value at least 1−2B², with no orientation convention imposed on the graph. -/
theorem the_vertical_component_of_the_measured_normal_of_a_framed_cartesian_material_graph_is_controlled_by_its_actual_slope
    (s:PaperSurface){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (a:ℝ)(ap:0<a)(T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀x y,T x ⬝ᵥ T y=x ⬝ᵥ y)
    (q:s.carrier)(u:ℂ→ℝ)(z:ℂ)(smooth:ContDiffAt ℝ ∞ u z)(B:ℝ)(bp:0≤B)
    (bound:∀v:ℂ,|fderiv ℝ u z v|≤B*‖v‖)
    (field:∀ᶠ w in 𝓝 z,∃v:s.carrier,T (a • s.position v-a • s.position q)=euclideanGraph u w)
    (p:s.carrier)(point:T (a • s.position p-a • s.position q)=euclideanGraph u z):
    let m:=coordinateToEuclidean (T.symm ![0,0,1])
    1-2*B^2≤|inner ℝ (ν (coordinateToEuclidean (s.position p))) m|:=by
  intro m
  let F:=euclideanGraph u
  let C:=T.symm.toContinuousLinearMap
  let P:=fun w=>a⁻¹ • (C (F w)+a • s.position q)
  have actual(v:s.carrier)(w:ℂ)(hw:T (a • s.position v-a • s.position q)=F w):P w=s.position v:=by
    have eq:=congrArg T.symm hw
    rw [T.symm_apply_apply] at eq
    have back:a • s.position v=C (F w)+a • s.position q:=sub_eq_iff_eq_add.mp eq
    dsimp only [P];rw [←back,inv_smul_smul₀ ap.ne']
  let n:=ν (coordinateToEuclidean (s.position p))
  let k:=T (surfaceCartesianEquiv n)
  have inM:∀ᶠ w in 𝓝 z,(coordinateToEuclidean ∘ P) w∈s.image:=by
    filter_upwards [field] with w am
    obtain ⟨v,hv⟩:=am;exact ⟨v,congrArg coordinateToEuclidean (actual v w hv).symm⟩
  have du:=smooth.differentiableAt (by simp)
  have diff:=(euclideanGraph_contDiffAt smooth).differentiableAt (by simp)
  have dx:=coordinateToEuclidean.hasFDerivAt.comp z (((C.hasFDerivAt.comp z diff.hasFDerivAt).add_const (a • s.position q)).const_smul a⁻¹)
  have tangent(v:ℂ):![v.re,v.im,fderiv ℝ u z v] ⬝ᵥ k=0:=by
    have per:=normal.perpendicular (coordinateToEuclidean ∘ P) z _ dx inM v
    change inner ℝ (coordinateToEuclidean (a⁻¹ • C (fderiv ℝ F z v))) (ν (coordinateToEuclidean (P z)))=0 at per
    rw [actual p z point,map_smul,real_inner_smul_left] at per
    have unscaled:inner ℝ (coordinateToEuclidean (C (fderiv ℝ F z v))) (coordinateToEuclidean (surfaceCartesianEquiv n))=0:=(mul_eq_zero.mp per).resolve_left (inv_ne_zero ap.ne')
    rw [disk_cartesian_inner] at unscaled
    have e:=orth (C (fderiv ℝ F z v)) (surfaceCartesianEquiv n)
    change T (T.symm (fderiv ℝ F z v)) ⬝ᵥ k=_ at e
    rw [T.apply_symm_apply,unscaled] at e
    rwa [show fderiv ℝ F z v=![v.re,v.im,fderiv ℝ u z v] from euclideanGraph_fderiv du v] at e
  have nn:‖n‖=1:=normal.unit _ ⟨p,rfl⟩
  have kn:‖coordinateToEuclidean k‖=1:=(orthogonal_coord_norm_eq orth _).trans ((congrArg norm (surfaceEuclidean_toCartesian _)).trans nn)
  have sum:=norm_coord_sq k
  rw [kn,one_pow] at sum
  have two:|k 2|≤1:=by rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow];nlinarith only [sum,sq_nonneg (k 0),sq_nonneg (k 1)]
  have one: k 0= -(fderiv ℝ u z 1*k 2):=by
    have h:=tangent 1
    rw [dotProduct,Fin.sum_univ_three] at h
    change (1:ℂ).re*k 0+(1:ℂ).im*k 1+fderiv ℝ u z 1*k 2=0 at h
    simpa [eq_neg_iff_add_eq_zero] using h
  have imag:k 1= -(fderiv ℝ u z I*k 2):=by
    have h:=tangent I
    rw [dotProduct,Fin.sum_univ_three] at h
    change (I:ℂ).re*k 0+(I:ℂ).im*k 1+fderiv ℝ u z I*k 2=0 at h
    simpa [eq_neg_iff_add_eq_zero] using h
  have b1:|fderiv ℝ u z 1|≤B:=by simpa only [norm_one,mul_one] using bound 1
  have bI:|fderiv ℝ u z I|≤B:=by simpa only [norm_I,mul_one] using bound I
  have h0:|k 0|≤B:=by rw [one,abs_neg,abs_mul];exact (mul_le_mul b1 two (abs_nonneg _) bp).trans (by rw [mul_one])
  have h1:|k 1|≤B:=by rw [imag,abs_neg,abs_mul];exact (mul_le_mul bI two (abs_nonneg _) bp).trans (by rw [mul_one])
  have coord:inner ℝ n m=k 2:=(each_original_material_polar_frame_has_unit_physical_directions_and_exact_radial_reconstruction T orth 0).2.2.2.1 n
  rw [show inner ℝ (ν (coordinateToEuclidean (s.position p))) m=k 2 from coord]
  nlinarith only [sum,(sq_le_sq₀ (abs_nonneg _) bp).mpr h0,(sq_le_sq₀ (abs_nonneg _) bp).mpr h1,
    sq_abs (k 0),sq_abs (k 1),sq_abs (k 2),mul_nonneg (abs_nonneg (k 2)) (sub_nonneg.mpr two)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vertical_component_of_the_measured_normal_of_a_framed_cartesian_material_graph_is_controlled_by_its_actual_slope
