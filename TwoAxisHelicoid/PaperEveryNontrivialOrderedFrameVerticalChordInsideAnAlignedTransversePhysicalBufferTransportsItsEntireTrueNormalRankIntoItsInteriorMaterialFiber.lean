import TwoAxisHelicoid.PaperNearlyNormalMaterialChordsInConvexTransverseObservationRegionsHaveTheirFullOriginalRanksTransportedToAnActualReturnInThePrescribedNormalDirection
import TwoAxisHelicoid.PaperThePhysicalHeightAndTheTrueProjectedLengthOfAnyGraphFrameVerticalChordAreControlledByTheActualAngleBetweenTheTwoPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem an_actual_chord_vertical_in_an_aligned_ordered_frame_with_increasing_true_height_has_a_genuine_return_in_the_true_normal_fiber_with_full_rank_control
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v){m:E3}(unit:‖m‖=1)
    (aligned:‖graphFrameHorizontal T m‖≤1/32){p q:s.carrier}{r:ℝ}(rp:0<r):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let x:=π (X p)
    let y:=π (X q)
    let b:=inner ℝ (X p) m
    let e:=inner ℝ (X q) m
    graphFrameHorizontal T (X q-X p)=0 → b<e → dist (X q) (X p)≤r →
    (∀v:s.carrier,dist (X v) (X p)≤8*r → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    ∃g:C(unitInterval,ℝ),g 1=e ∧ b<g 0 ∧ (∀t,x+t.val • (y-x)+g t • m∈ball (X p) (8*r)∩range X) ∧
      Nonempty ({h:ℝ|b<h ∧ h<g 0 ∧ x+h • m∈range X} ↪
        {t:unitInterval|0<t ∧ t<1 ∧ X p+t.val • (X q-X p)∈range X}):=by
  intro X π x y b e vertical order short angle
  let d:=X q-X p
  let P:=concentrationPlaneProjection unit
  have dp:0<‖d‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq=>order.ne (congrArg (fun z:E3=>inner ℝ z m) eq.symm)))
  have proj(v:E3):concentrationPlaneInclusion unit (P v)=π v:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm
      ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have dist':dist x y=‖P d‖:=by
    rw [dist_comm,dist_eq_norm,←(concentrationPlaneProjection_properties unit).2.2.2 (P d),proj]
    congr 1
    change (X q-inner ℝ (X q) m • m)-(X p-inner ℝ (X p) m • m)=(X q-X p)-inner ℝ (X q-X p) m • m
    rw [inner_sub_left,sub_smul];abel
  obtain ⟨projected,alt⟩:=(the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T orth unit d).2 vertical
  have cap:1/2 < |T (surfaceCartesianEquiv m) 2|:=by
    have id:=graphFrameHorizontal_norm_identity T orth m
    rw [unit,one_pow] at id
    by_contra! bad
    nlinarith only [id,mul_self_le_mul_self (norm_nonneg _) aligned,mul_self_le_mul_self (abs_nonneg _) bad,sq_abs (T (surfaceCartesianEquiv m) 2)]
  have hgt:|inner ℝ d m|=e-b:=by change |inner ℝ (X q-X p) m|=e-b;rw [inner_sub_left,abs_of_pos (sub_pos.mpr order)]
  have tilt:8*dist x y<e-b:=by
    rw [dist',projected,←hgt,alt]
    nlinarith only [mul_le_mul_of_nonneg_right aligned dp.le,mul_lt_mul_of_pos_right cap dp,dp]
  have shorter:dist x y<r:=by
    rw [dist',projected]
    change ‖X q-X p‖≤r at short
    nlinarith only [mul_le_mul_of_nonneg_right aligned dp.le,short,rp]
  have flat(z:E3):inner ℝ (π z) m=0:=by
    rw [show π z=z-inner ℝ z m • m by rfl,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]
  have start:X p=x+b • m:=by change X p=(X p-b • m)+b • m;abel
  have finish:X q=y+e • m:=by change X q=(X q-e • m)+e • m;abel
  have left:closedBall (X p) (4*r)⊆ball (X p) (8*r):=closedBall_subset_ball (by linarith)
  have right:closedBall (X q) (4*r)⊆ball (X p) (8*r):=by
    intro z hz
    exact mem_ball.mpr (by linarith only [dist_triangle z (X q) (X p),mem_closedBall.mp hz,short,rp])
  exact every_nearly_normal_original_chord_with_a_transverse_physical_buffer_at_both_ends_bounds_the_entire_true_normal_rank_under_its_actual_return s normal ap unit isOpen_ball (convex_ball _ _) rp ((flat _).trans (flat _).symm) shorter tilt start finish left right
    (fun w hw=>angle w (mem_ball.mp hw).le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_chord_vertical_in_an_aligned_ordered_frame_with_increasing_true_height_has_a_genuine_return_in_the_true_normal_fiber_with_full_rank_control
