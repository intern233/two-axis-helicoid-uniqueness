import TwoAxisHelicoid.PaperEveryMaterialIntervalLiftOfOneTurnEnclosingAGenuineSecondarySingularityHasDistinctOriginalEndpointsUniformlyInAnArbitraryFiniteAnnulus
import TwoAxisHelicoid.PaperEveryContinuousPathOnEitherPuncturedFaceOfANonemptySecondarySlabHasGenuineParameterizedLiftsOnTheOriginalSurfacesInAnyStrictInteriorThinBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval
/-- At both faces there really are nontrivial original returns, with their
entire prescribed once-around trajectory in an arbitrarily thin strictly
interior band. Their initial and terminal material heights are different. -/
theorem every_circle_enclosing_the_puncture_of_either_face_of_a_nonempty_secondary_slab_has_actual_strictly_interior_one_turn_returns_of_nonzero_original_height_increment
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
    (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty → ∀v:E3,v=lo ∨ v=hi →
      ∀c:E3,H c=H v → ∀r:ℝ,‖P v-P c‖<r → ∀e:OrientationCircle ≃ₜ sphere (0:ℂ) 1,∀ε>0,
      ∀ᶠ i in (D.l:Filter ℕ),∃f:I→s.carrier,Continuous f ∧ f 0≠f 1 ∧ H (Z i (f 0))≠H (Z i (f 1)) ∧
        ∀u:I,P (Z i (f u))=P c+r • (e ((u.val:ℝ):OrientationCircle):ℂ) ∧
          H (Z i (f u))∈Ioo (H lo) (H hi) ∧ |H (Z i (f u))-H v|<ε := by
  intro o b Y Z S H P L here lo low hi high K gap ne v face c ch r inside e ε ep
  have vs:v∈S:=face.elim (fun eq=>eq ▸ low) (fun eq=>eq ▸ high)
  let J:=concentrationPlaneInclusion flat.1
  let ray:=fun u:I=>(e ((u.val:ℝ):OrientationCircle):ℂ)
  have cr:Continuous ray:=continuous_subtype_val.comp (e.continuous.comp (by fun_prop))
  let γ:=fun u:I=>c+J (r • ray u)
  have cγ:Continuous γ:=continuous_const.add (J.continuous.comp (cr.const_smul r))
  have gp(u:I):P (γ u)=P c+r • ray u:=by
    change P (c+J _)=_
    rw [map_add,(concentrationPlaneProjection_properties flat.1).1]
  have normray(u:I):‖ray u‖=1:=mem_sphere_zero_iff_norm.mp (e ((u.val:ℝ):OrientationCircle)).property
  have rp:0<r:=(norm_nonneg _).trans_lt inside
  have reg(u:I):H (γ u)=H v ∧ γ u≠v:=by
    have perp:inner ℝ (J (r • ray u)) n=0:=(normalReferencePlane_mem _ _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    refine ⟨?_,?_⟩
    · change inner ℝ n (c+J _)=H v
      rw [inner_add_right,real_inner_comm (J _) n,perp,add_zero];exact ch
    · intro x
      have eq:=gp u
      rw [x] at eq
      have nrm:‖P v-P c‖=r:=by rw [eq,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg rp.le,normray,mul_one]
      exact inside.ne nrm
  have phys(i:ℕ)(q:s.carrier):Z i q=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i):=by
    dsimp only [Z,Y,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  obtain ⟨h,hp,noClose⟩:=all_original_material_lifts_of_a_full_revolution_around_a_secondary_singularity_have_distinct_endpoints_uniformly_in_a_bounded_annulus
    (hi:=r) s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here vs flat.1 ch inside
  obtain lift:=every_specified_continuous_path_on_either_punctured_face_of_a_nonempty_secondary_singular_gap_has_actual_original_lifts_projecting_exactly_to_it_inside_any_strict_interior_thin_band
    D nz wh flat normal p tp tz here lo low hi high gap ne v face γ cγ reg (min ε h) (lt_min ep hp)
  have sameRay:ray 0=ray 1:=by
    change (e ((0:ℝ):OrientationCircle):ℂ)=(e ((1:ℝ):OrientationCircle):ℂ)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  filter_upwards [noClose,lift] with i exclude ⟨f,cf,law⟩
  have track(u:I):P (Z i (f u))=P c+r • ray u:=(law u).1.trans (gp u)
  have ends:f 0≠f 1:=exclude r le_rfl le_rfl e f cf (fun u=>by rw [←phys];exact track u) (fun u=>by rw [←phys];exact ((law u).2.2.trans_le (min_le_right _ _)).le)
  refine ⟨f,cf,ends,?_,fun u=>⟨track u,(law u).2.1,(law u).2.2.trans_le (min_le_left _ _)⟩⟩
  intro eq
  have proj:P (Z i (f 0))=P (Z i (f 1)):=by rw [track,track,sameRay]
  have image:=plane_projection_and_height_separate_points flat.1 proj (by rw [real_inner_comm n (Z i (f 0)),real_inner_comm n (Z i (f 1))];exact eq)
  exact ends ((surfaceCartesianEquiv.symm.injective.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (div_pos (D.marks.positive i) (tp i))).injective) image)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_circle_enclosing_the_puncture_of_either_face_of_a_nonempty_secondary_slab_has_actual_strictly_interior_one_turn_returns_of_nonzero_original_height_increment
