import TwoAxisHelicoid.PaperOneTrueLinearIsometryCarriesAnOrderedFramePlaneToTheGenuineFlatPlaneAndDisplacesEveryVectorByAtMostTwiceItsTrueNormalComponent
import TwoAxisHelicoid.PaperThePhysicalHeightAndTheTrueProjectedLengthOfAnyGraphFrameVerticalChordAreControlledByTheActualAngleBetweenTheTwoPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem an_orthogonal_spiral_frame_admits_a_single_genuine_planar_linear_isometry_approximating_the_true_projection_of_every_physical_vector_by_its_old_horizontal_coordinate
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v){m:E3}(unit:‖m‖=1):
    let H:=graphFrameHorizontal T
    let P:=concentrationPlaneProjection unit
    ∃U:ℂ→ₗᵢ[ℝ]ℂ,∀v:E3,dist (P v) (U (H v))≤|T (surfaceCartesianEquiv v) 2|+2*‖H v‖*‖H m‖:=by
  intro H P
  let C:ℂ→ₗ[ℝ](Fin 3→ℝ):=
    {toFun:=fun z=>![z.re,z.im,0]
     map_add':=by intro z w;funext j;fin_cases j <;> simp
     map_smul':=by intro c z;funext j;fin_cases j <;> simp}
  let F:=coordinateToEuclidean.toLinearMap.comp (T.symm.toLinearMap.comp C)
  let e:=coordinateToEuclidean (T.symm ![0,0,1])
  have cube(z:ℂ):T (surfaceCartesianEquiv (F z))=![z.re,z.im,0]:=by
    change T (surfaceCartesianEquiv (coordinateToEuclidean (T.symm _)))=_;rw [surfaceCartesian_toEuclidean,T.apply_symm_apply];rfl
  have axis:T (surfaceCartesianEquiv e)=![0,0,1]:=by dsimp only [e];rw [surfaceCartesian_toEuclidean,T.apply_symm_apply]
  have hF(z:ℂ):H (F z)=z:=by apply Complex.ext <;> [exact congrFun (cube z) 0;exact congrFun (cube z) 1]
  have vF(z:ℂ):T (surfaceCartesianEquiv (F z)) 2=0:=congrFun (cube z) 2
  have hE:H e=0:=by apply Complex.ext <;> [exact congrFun axis 0;exact congrFun axis 1]
  have vE:T (surfaceCartesianEquiv e) 2=1:=congrFun axis 2
  have normF(z:ℂ):‖F z‖=‖z‖:=by
    have eq:‖H (F z)‖^2+(T (surfaceCartesianEquiv (F z)) 2)^2=‖F z‖^2:=graphFrameHorizontal_norm_identity T orth _
    rw [hF,vF] at eq
    nlinarith only [eq,norm_nonneg (F z),norm_nonneg z]
  have unitE:‖e‖=1:=by
    have eq:‖H e‖^2+(T (surfaceCartesianEquiv e) 2)^2=‖e‖^2:=graphFrameHorizontal_norm_identity T orth _
    rw [hE,vE,norm_zero] at eq
    nlinarith only [eq,norm_nonneg e]
  have hor(z:ℂ):inner ℝ (F z) e=0:=by
    have eq:=orth (surfaceCartesianEquiv (F z)) (surfaceCartesianEquiv e)
    rw [cube,axis] at eq
    have zero:![z.re,z.im,(0:ℝ)] ⬝ᵥ ![0,0,1]=0:=by simp [dotProduct,Fin.sum_univ_three]
    rw [zero,←disk_cartesian_inner,surfaceEuclidean_toCartesian,surfaceEuclidean_toCartesian] at eq
    exact eq.symm
  obtain ⟨J,_,bound⟩:=two_unoriented_euclidean_planes_admit_one_global_orthogonal_identification_moving_each_horizontal_vector_by_at_most_twice_its_component_in_the_prescribed_true_normal_direction unitE unit
  let L:=P.toLinearMap.comp (J.toLinearMap.comp F)
  have ident(v:E3):concentrationPlaneInclusion unit (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have iso(z:ℂ):‖L z‖=‖z‖:=by
    change ‖P (J (F z))‖=_
    rw [←(concentrationPlaneProjection_properties unit).2.2.2 (P (J (F z))),ident,(bound (F z) (hor z)).1,zero_smul,sub_zero,J.norm_map,normF]
  let U:ℂ→ₗᵢ[ℝ]ℂ:=⟨L,iso⟩
  refine ⟨U,?_⟩
  intro v
  have rem:v-F (H v)=T (surfaceCartesianEquiv v) 2 • e:=by
    apply surfaceCartesianEquiv.injective
    apply T.injective
    rw [surfaceCartesianEquiv.map_sub,T.map_sub,cube,surfaceCartesianEquiv.map_smul,T.map_smul,axis]
    funext j
    fin_cases j <;> simp [H,graphFrameHorizontal]
  have sep:dist v (F (H v))=|T (surfaceCartesianEquiv v) 2|:=by rw [dist_eq_norm,rem,norm_smul,Real.norm_eq_abs,unitE,mul_one]
  have height:=(the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T orth unit (F (H v))).1
  change |inner ℝ (F (H v)) m|≤‖H (F (H v))‖*‖H m‖+|T (surfaceCartesianEquiv (F (H v))) 2| at height
  rw [hF,vF,abs_zero,add_zero] at height
  have distP(x y:E3):dist (P x) (P y)≤dist x y:=by rw [dist_eq_norm,←P.map_sub,dist_eq_norm];exact (concentrationPlaneProjection_properties unit).2.2.1 _
  have move:= (bound (F (H v)) (hor _)).2
  change dist (P v) (P (J (F (H v))))≤_
  calc
    dist (P v) (P (J (F (H v))))≤dist v (J (F (H v))):=distP _ _
    _≤dist v (F (H v))+dist (F (H v)) (J (F (H v))):=dist_triangle _ _ _
    _≤_:=by rw [sep,dist_comm (F (H v))];nlinarith only [move,height]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_orthogonal_spiral_frame_admits_a_single_genuine_planar_linear_isometry_approximating_the_true_projection_of_every_physical_vector_by_its_old_horizontal_coordinate
