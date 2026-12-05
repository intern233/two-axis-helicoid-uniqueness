import TwoAxisHelicoid.PaperTheSignedTrueColumnBandFrameIsAnActualGlobalOrthogonalSpatialIsometryAndItsPhysicalBandFibersRecoverBothOriginalProjectionAndCartesianHeight
import TwoAxisHelicoid.CM1PushoffLoopCore
import TwoAxisHelicoid.PaperProperRotation
import TwoAxisHelicoid.TubePushOffDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem the_actual_spatial_colding_minicozzi_column_frame_preserves_the_original_proper_minimal_immersion_and_transports_its_global_unit_normal_with_exact_signed_vertical_component
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1)
    {e:ℝ}(sg:e=1 ∨ e= -1)(z:E3):
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let Y:=fun q:s.carrier=>signedTrueColumnCartesianFrame unit e (X q-z)
    IsClosedEmbedding Y ∧ (∀q,RegularImmersionChart Y (chartAt ℂ q)) ∧
      (∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) ∧
      ∃n:s.carrier→E3,Continuous n ∧ (∀q,TubeUnitNormalAt Y q (n q)) ∧
        ∀q,n q 2= -e*inner ℝ (N (coordinateToEuclidean (s.position q))) m:=by
  intro X Y
  obtain ⟨T,t⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry unit sg
  let P:=fun q:s.carrier=>a • s.position q
  have emb:IsClosedEmbedding P:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp s.closedEmbedding
  have reg(q:s.carrier):RegularImmersionChart P (chartAt ℂ q):=by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) ap 0
  have min(q:s.carrier):coordinateMeanCurvature (P ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0:=by
    change coordinateMeanCurvature (fun w=>a • s.position ((chartAt ℂ q).symm w)) ((chartAt ℂ q) q)=0
    simpa only [sub_zero,Function.comp_apply] using coordinate_minimal_dilation_translation ap.ne' 0 (s.minimal q)
  have eq:Y=(fun q=> -surfaceCartesianEquiv (T z)+paperRotationCoordinates T (P q)):=by
    funext q
    have frame(x:E3):signedTrueColumnCartesianFrame unit e x=surfaceCartesianEquiv (T x):=by rw [t,surfaceCartesian_toEuclidean]
    change signedTrueColumnCartesianFrame unit e (X q-z)=_
    rw [frame,T.map_sub,surfaceCartesianEquiv.map_sub]
    change surfaceCartesianEquiv (T (a • coordinateToEuclidean (s.position q)))-surfaceCartesianEquiv (T z)= -surfaceCartesianEquiv (T z)+surfaceCartesianEquiv (T (coordinateToEuclidean (a • s.position q)))
    rw [coordinateToEuclidean.map_smul];abel
  have struct:=cm1_orthogonal_affine_preserves_minimal_surface emb reg min (paperRotationCoordinates T) (paperRotationCoordinates_inner T) (-surfaceCartesianEquiv (T z))
  rw [←eq] at struct
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let n:=fun q:s.carrier=>T (N (coordinateToEuclidean (s.position q)))
  refine ⟨struct.1,struct.2.1,struct.2.2.1,n,T.continuous.comp nc,?_,?_⟩
  · intro q
    let χ:=chartAt ℂ q
    let D:=fderiv ℝ (X ∘ χ.symm) (χ q)
    obtain ⟨smooth,_,tan⟩:=scaled_original_surface_smooth_normal_chart s orth ap q
    have df:HasFDerivAt (X ∘ χ.symm) D (χ q):=(smooth.differentiableAt (by simp)).hasFDerivAt
    change TubeUnitNormalAt Y q (T (N (coordinateToEuclidean (s.position q))))
    refine ⟨(T.norm_map _).trans (nu q),χ,struct.2.1 q,mem_chart_source ℂ q,?_⟩
    intro v
    have ty:(coordinateToEuclidean ∘ (Y ∘ χ.symm))=fun w=>T ((X ∘ χ.symm) w-z):=funext (fun w=>(t _).symm)
    have der:=T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp (χ q) (df.sub_const z)
    have der':HasFDerivAt (fun w=>T ((X ∘ χ.symm) w-z)) (T.toContinuousLinearEquiv.toContinuousLinearMap.comp D) (χ q):=der
    rw [ty,der'.fderiv]
    change inner ℝ (T (N (coordinateToEuclidean (s.position q)))) (T (D v))=0
    rw [T.inner_map_map,real_inner_comm]
    exact tan v
  · intro q
    change T (N (coordinateToEuclidean (s.position q))) 2=_
    rw [t];rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_spatial_colding_minicozzi_column_frame_preserves_the_original_proper_minimal_immersion_and_transports_its_global_unit_normal_with_exact_signed_vertical_component
