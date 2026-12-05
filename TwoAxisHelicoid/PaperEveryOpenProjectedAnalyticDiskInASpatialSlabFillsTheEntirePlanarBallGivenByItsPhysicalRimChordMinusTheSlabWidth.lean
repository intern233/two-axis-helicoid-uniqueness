import TwoAxisHelicoid.PaperACompactGenuineShallowMaterialGraphPreventsEveryConnectedOriginalSetWhoseMiddleHeightBandProjectsIntoItsInteriorFromCrossingBothSidesRegardlessOfPathLength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

/-- A spatial chord splits into its planar displacement and its signed height change. -/
theorem the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference
    {n:E3}(unit:‖n‖=1)(x y:E3):dist x y≤dist (concentrationPlaneProjection unit x) (concentrationPlaneProjection unit y)+|inner ℝ n x-inner ℝ n y| := by
  let J:=concentrationPlaneInclusion unit
  let P:=concentrationPlaneProjection unit
  let v:=x-y
  have proj:P v=P (J (P v)):=(concentrationPlaneProjection_properties unit).1 _ |>.symm
  have eq:=a_spatial_point_with_prescribed_projection_is_the_exact_normal_displacement_from_its_planar_foot unit v (J (P v)) proj
  have orth:inner ℝ n (J (P v))=0:=by
    rw [real_inner_comm]
    exact (normalReferencePlane_mem n (J (P v))).mp ((normalReferencePlaneCoordinates unit) (P v)).property
  rw [orth,sub_zero] at eq
  have tri:=norm_add_le (J (P v)) (inner ℝ n v • n)
  rw [←eq,norm_smul,unit,mul_one,Real.norm_eq_abs,(concentrationPlaneProjection_properties unit).2.2.2] at tri
  simpa only [v,dist_eq_norm,map_sub,inner_sub_right] using tri

/-- If a physical disk lives between two levels and its interior projects
openly, every projected target closer than its rim distance minus the slab
width is hit at an interior parameter point. -/
theorem a_disk_in_a_spatial_slab_with_open_projection_covers_the_entire_projected_ball_of_its_boundary_chord_minus_the_slab_width
    (X:ℂ→E3){n:E3}(unit:‖n‖=1){d B h k:ℝ}(dp:0<d)(cont:ContinuousOn X (closedBall 0 d)):
    let P:=concentrationPlaneProjection unit
    IsOpen ((P ∘ X) '' ball (0:ℂ) d) →
    (∀u∈closedBall (0:ℂ) d,inner ℝ n (X u)∈Icc h k) →
    (∀u∈sphere (0:ℂ) d,B≤dist (X u) (X 0)) →
    ball (P (X 0)) (B-(k-h))⊆(P ∘ X) '' ball (0:ℂ) d := by
  intro P op slab rim
  let F:=P ∘ X
  let U:=ball (F 0) (B-(k-h))
  have cover:∀x∈U,x∈F '' closedBall (0:ℂ) d → x∈F '' ball (0:ℂ) d:=by
    rintro _ low ⟨u,ub,rfl⟩
    by_cases inside:u∈ball (0:ℂ) d
    · exact ⟨u,inside,rfl⟩
    · have onrim:u∈sphere (0:ℂ) d:=mem_sphere.mpr (le_antisymm (mem_closedBall.mp ub) (not_lt.mp inside))
      have chord:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference unit (X u) (X 0)
      have uh:=slab u ub
      have oh:=slab 0 (mem_closedBall_self dp.le)
      have th:|inner ℝ n (X u)-inner ℝ n (X 0)|≤k-h:=abs_le.mpr ⟨by linarith only [uh.1,oh.2],by linarith only [uh.2,oh.1]⟩
      have close:Metric.ball (F 0) (B-(k-h)) (F u):=low
      have dd:dist (concentrationPlaneProjection unit (X u)) (concentrationPlaneProjection unit (X 0))<B-(k-h):=mem_ball.mp close
      exact False.elim (by linarith only [dd,chord,th,rim u onrim])
  intro q inball
  have qp:0<B-(k-h):=(dist_nonneg.trans_lt (mem_ball.mp inball))
  let T:Set U:=(Subtype.val:U→ℂ) ⁻¹' F '' closedBall (0:ℂ) d
  have closed:IsClosed T:=((isCompact_closedBall (0:ℂ) d).image_of_continuousOn (P.continuous.comp_continuousOn cont)).isClosed.preimage continuous_subtype_val
  have opT:IsOpen T:=by
    have eq:T=(Subtype.val:U→ℂ) ⁻¹' F '' ball (0:ℂ) d:=by
      ext u
      change (u:ℂ)∈F '' closedBall 0 d ↔ (u:ℂ)∈F '' ball 0 d
      exact ⟨cover _ u.property,fun hx=>image_mono ball_subset_closedBall hx⟩
    rw [eq];exact op.preimage continuous_subtype_val
  let _:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  have center:T.Nonempty:=⟨⟨F 0,mem_ball_self qp⟩,0,mem_closedBall_self dp.le,rfl⟩
  have full: T=univ:=(show IsClopen T from ⟨closed,opT⟩).eq_univ center
  exact cover q inball (show (⟨q,inball⟩:U)∈T from full.symm ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_disk_in_a_spatial_slab_with_open_projection_covers_the_entire_projected_ball_of_its_boundary_chord_minus_the_slab_width
