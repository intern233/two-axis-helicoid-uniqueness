import TwoAxisHelicoid.PaperClosedLiftsOfBasedLoopsOnTheActualProjectedCircleProduceAnEmbeddedSingleTurnSectionOfThatEntireExactCircleThroughTheOriginalLeafSeed
import TwoAxisHelicoid.PaperAPathInATruePrimaryLeafFromABoundedMarkToALargerHorizontalRadiusMeetsTheFirstCylinderInTheClosureOfASingleConnectedInteriorSetContainingTheMark
set_option maxHeartbeats 960000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The connected approach to the rim stays strictly on its projected
inner side and contains the original prescribed mark. -/
theorem every_interior_point_of_a_positive_first_merger_leaf_reaches_the_prescribed_nonflat_height_in_the_projected_disk_or_has_a_single_turn_jordan_rim_approached_from_inside_by_that_very_point :
    ∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3},IsFlatBlowdownPlane D.atlas n 0 →
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν → ∀P:E3→L[ℝ]ℂ,(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
    ∀c>0,(∀d∈Ioc (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n d) →
    ∃R>0,∀B>R,∀x:E3,∀xr:x∈D.L\D.P,‖P x‖<B → inner ℝ x n∈Ioo (0:ℝ) c →
      (∃v∈D.atlas.leaf x,inner ℝ v n=c ∧ ‖P v‖≤B) ∨
      letI:=D.atlas.intrinsicLeafTopology xr
      ∃y:IntrinsicBlowdownLeaf D.atlas x,‖P y.position‖=B ∧ inner ℝ y.position n∈Ioo (0:ℝ) c ∧
        ∃J:Set (IntrinsicBlowdownLeaf D.atlas x),IsConnected J ∧ ⟨x,D.atlas.mem_leaf_self x⟩∈J ∧
          y∈closure J ∧ (∀v∈J,‖P v.position‖<B) ∧ ∃σ:C(Circle,E3),σ 1=y.position ∧ Injective σ ∧
            ∀u:Circle,σ u∈D.atlas.leaf x ∧ P (σ u)=(u:ℂ)*P y.position ∧ inner ℝ (σ u) n<c := by
  classical
  intro s core a D n flat ν normal P pn split c cp gap
  obtain ⟨R,rp,loop⟩:=below_a_nonflat_positive_height_every_low_primary_first_merger_seed_on_a_far_cylinder_meets_that_height_on_the_cylinder_or_has_closed_lifts_of_every_based_projected_loop D flat normal P pn split c cp gap
  refine ⟨R,rp,?_⟩
  intro B big x xr inside xh
  by_cases hit:∃v∈D.atlas.leaf x,inner ℝ v n=c ∧ ‖P v‖≤B
  · exact Or.inl hit
  right
  let A:=D.atlas
  let _:=A.intrinsicLeafTopology xr
  let _:=A.intrinsicLeaf_pathConnected xr
  let L:=IntrinsicBlowdownLeaf A x
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let xc:=A.intrinsicLeaf_position_continuous xr
  let p:L:=⟨x,A.mem_leaf_self x⟩
  let h:=fun q:L=>inner ℝ (X q) n
  have hc:Continuous h:=xc.inner continuous_const
  have positive:=((a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks A D.singular D.regular D.hits D.outside flat xr xh.1.ne').resolve_right (fun bad=>xh.1.asymm (bad x (A.mem_leaf_self x))))
  let b:=max ‖x‖ (B+c+1)
  obtain ⟨z,zl,zh,zr⟩:=every_actual_regular_first_merger_leaf_at_a_nonflat_nonzero_height_reaches_every_larger_physical_sphere_at_its_own_height D flat normal xr (gap _ ⟨xh.1,xh.2.le⟩) b (le_max_left _ _)
  have large:B≤‖P z‖:=by
    have hh:=split z
    rw [zr,zh,abs_of_pos xh.1] at hh
    linarith only [le_max_right ‖x‖ (B+c+1),hh,xh.2]
  let q:L:=⟨z,zl⟩
  obtain ⟨y,rad,J,jc,initial,edge,within⟩:=any_path_from_inside_a_projected_cylinder_to_its_exterior_has_a_first_boundary_point_in_the_closure_of_a_connected_strictly_interior_set_containing_its_start (fun v:L=>P (X v)) (P.continuous.comp xc) (PathConnectedSpace.somePath p q) inside large
  have below(v:L)(vj:v∈J):h v<c:=by
    by_contra! ge
    obtain ⟨u,uj,ht⟩:=jc.isPreconnected.intermediate_value initial vj hc.continuousOn (show c∈Icc (h p) (h v) from ⟨xh.2.le,ge⟩)
    exact hit ⟨u.position,u.mem_leaf,ht,(within u uj).le⟩
  have close:h y≤c:=closure_minimal (fun v vj=>(below v vj).le) (show IsClosed {v:L|h v≤c} from isClosed_le hc continuous_const) edge
  have safe:h y<c:=lt_of_le_of_ne close (fun eq=>hit ⟨y.position,y.mem_leaf,eq,rad.le⟩)
  have yh:inner ℝ y.position n∈Ioo (0:ℝ) c:=⟨positive _ y.mem_leaf,safe⟩
  have eq:A.leaf y.position=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right fun ds=>Set.disjoint_left.mp ds (A.mem_leaf_self _) y.mem_leaf
  have lowR:R<‖P y.position‖:=by rw [show ‖P y.position‖=B from rad];exact big
  have based:=(loop y.position (A.leaf_subset_regular xr y.mem_leaf) lowR yh).resolve_left (by
    rintro ⟨v,vl,l,r⟩
    exact hit ⟨v,eq ▸ vl,l,(r.trans rad).le⟩)
  let S:=A.leaf x∩{v:E3|inner ℝ v n<c}
  obtain ⟨σ,sy,injσ,all⟩:=actual_closed_lifts_of_circular_loops_give_a_genuine_continuous_one_turn_section_over_the_whole_exact_projected_circle P S y.position (norm_pos_iff.mp (rp.trans lowR)) (by
    intro β base closed size
    obtain ⟨γ,g0,g1,proj⟩:=based β base closed size
    exact ⟨γ,g0,g1,fun t=>⟨⟨eq ▸ (proj t).1,(proj t).2.2⟩,(proj t).2.1⟩⟩)
  exact ⟨y,rad,yh,J,jc,initial,edge,within,σ,sy,injσ,fun u=>⟨(all u).1.1,(all u).2,(all u).1.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_interior_point_of_a_positive_first_merger_leaf_reaches_the_prescribed_nonflat_height_in_the_projected_disk_or_has_a_single_turn_jordan_rim_approached_from_inside_by_that_very_point
