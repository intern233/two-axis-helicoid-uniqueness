import TwoAxisHelicoid.PaperEveryTransverseLinearProjectionOnTheSpatialSubtypeOfANonflatLeafOfAnArbitrarilyRecenteredBlowdownIsALocalHomeomorphism
import TwoAxisHelicoid.PaperEveryContinuousActualPrimaryLeafLogarithmicSectionWithQuarterTiltOverAnyOpenSetAndAnyPhysicalCenterFormsAnOrderedMinimalGraphPairWithItsHorizontalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem log_pair_with_zero {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}
    (flat:D.flatPlane n 0)(xr:x∈D.L\D.P)(nf:¬D.flatPlane n (inner ℝ x n)){U:Set ℂ}(op:IsOpen U)
    (Y:ℂ→E3)(member:∀z,Y z∈D.leaf x)(cy:ContinuousOn Y U)
    (proj:∀z∈U,concentrationPlaneProjection flat.1 (Y z)=Complex.exp z)
    (pos:∀z∈U,0 < inner ℝ (Y z) n)
    (tilt:∀z∈U,∀v∈D.tangentPlane (Y z),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4):
    CMLogSeparationPair (fun _=>0) (fun z=>inner ℝ (Y z) n) U:=by
  have reg:x+D.center∈D.raw.L\D.raw.P:=xr
  let _:=D.raw.atlas.intrinsicLeafTopology reg
  let M:=IntrinsicBlowdownLeaf D.raw.atlas (x+D.center)
  let X:=fun q:M=>q.position-D.center
  let Z:ℂ→M:=fun z=>⟨Y z+D.center,member z⟩
  have eq:X ∘ Z=Y:=funext (fun z=>add_sub_cancel_right (Y z) D.center)
  have emb:= (D.on_every_nonflat_leaf_the_actual_intrinsic_position_minus_the_chosen_center_is_an_embedding_onto_the_relative_leaf_and_each_transverse_projection_is_a_local_homeomorphism flat xr nf).1
  have cz:ContinuousOn Z U:=emb.isInducing.continuousOn_iff.mpr (show ContinuousOn (X ∘ Z) U from eq ▸ cy)
  have ze(z:ℂ):(Z z).position=Y z+D.center:=rfl
  have original:=D.raw.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero reg flat.1 D.center op Z cz
  simpa only [ze,add_sub_cancel_right] using original (fun z hz=>by simpa only [ze,add_sub_cancel_right] using proj z hz) (fun z hz=>by simpa only [ze,add_sub_cancel_right] using pos z hz) tilt
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.log_pair_with_zero
