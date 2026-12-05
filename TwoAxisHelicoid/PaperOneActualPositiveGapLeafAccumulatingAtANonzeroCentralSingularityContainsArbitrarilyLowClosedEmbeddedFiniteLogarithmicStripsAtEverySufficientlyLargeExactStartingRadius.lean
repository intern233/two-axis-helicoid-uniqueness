import TwoAxisHelicoid.PaperTruePrimaryLogarithmicRectanglesOfAnyFiniteExteriorWidthAndTurnCountHaveOneStrictAngularSheetOrderAtEveryRadiusAndEveryStartingAngle
import TwoAxisHelicoid.PaperStrictOneTurnHeightOrderMakesAnActualContinuousLogarithmicPrimarySheetInjectiveOnAnEntireArbitraryWidthFiniteAngularAndRadialRectangle
import TwoAxisHelicoid.PaperThroughEveryNonflatHeightMarkOfAnyFirstMergerOneConnectedHorizontalSubsetOfItsOwnLeafMeetsEveryLargerProjectedCylinderAtExactlyThatHeight
set_option maxHeartbeats 1100000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The fixed leaf and the exact initial cylinder persist when the sheet
height tends to zero, even for arbitrarily many turns and radial decades. -/
theorem any_fixed_positive_primary_leaf_approaching_a_nonzero_central_singularity_contains_arbitrarily_low_embedded_logarithmic_rectangles_of_every_prescribed_size_at_all_large_exact_radii
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){w n:E3}
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){y:E3}(yr:y∈D.L\D.P)(pos:0< inner ℝ y n)
    (approach:∀h>0,∃x∈D.atlas.leaf y,dist x w<1 ∧ inner ℝ x n∈Ioo (0:ℝ) h)
    {W V:ℝ}(wp:0≤W)(vp:1≤V):
    ∃B>0,∀R>B,∀η>0,∃v∈D.atlas.leaf y,‖P v‖=R ∧
    ∃F:C(Icc (0:ℝ) W×Icc (0:ℝ) V,E3),Topology.IsClosedEmbedding F ∧
      F (⟨0,le_rfl,wp⟩,⟨0,le_rfl,zero_le_one.trans vp⟩)=v ∧
      ∀z,F z∈D.atlas.leaf y ∧ P (F z)=(Real.exp z.1.val:ℂ)*orientationRay (z.2.val:OrientationCircle)*P v ∧ inner ℝ (F z) n∈Ioo (0:ℝ) η := by
  let h:=fun v:E3=>inner ℝ v n
  have positive:∀z∈D.atlas.leaf y,0<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr pos.ne').resolve_right (fun bad=>pos.asymm (bad y (D.atlas.mem_leaf_self _)))
  have gap:∀c∈Ioo (0:ℝ) (h y),¬IsFlatBlowdownPlane D.atlas n c:=by
    intro c hc cap
    have above:∀z∈D.atlas.leaf y,c<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cap yr hc.2.ne').resolve_right (fun bad=>hc.2.asymm (bad y (D.atlas.mem_leaf_self _)))
    obtain ⟨x,xl,_,xh⟩:=approach c hc.1
    exact xh.2.asymm (above _ xl)
  obtain ⟨S,sp,A,a1,d,dp,draw⟩:=each_low_primary_gap_leaf_over_a_whole_prescribed_exterior_rectangle_has_one_strict_order_between_every_two_consecutive_turns_at_every_radius_and_initial_angle D ws nz wh flat normal P pn split pos gap wp vp
  let B:=max S (1+‖w‖)
  refine ⟨B,sp.trans_le (le_max_left _ _),?_⟩
  intro R large η ηp
  have ap:0<A:=zero_lt_one.trans_le a1
  obtain ⟨x,xl,xw,low⟩:=approach (min (h y) (min d (η/A))) (lt_min pos (lt_min dp (div_pos ηp ap)))
  have xh:h x<h y:=low.2.trans_le (min_le_left _ _)
  have inside:‖P x‖≤R:=by
    have tri:=dist_triangle x w 0
    simp only [dist_zero_right] at tri
    exact (pn x).trans ((by linarith only [tri,xw] : ‖x‖≤1+‖w‖).trans ((le_max_right _ _).trans_lt large).le)
  have xr:=D.atlas.leaf_subset_regular yr xl
  have eq:D.atlas.leaf x=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) xl
  obtain ⟨C,_,_,inc,heights,hits⟩:=through_each_nonflat_primary_mark_one_connected_actual_horizontal_slice_of_its_leaf_crosses_every_larger_projected_cylinder D flat normal xr (gap _ ⟨low.1,xh⟩) P split
  obtain ⟨v,vc,vr⟩:=hits R inside
  have vl:v∈D.atlas.leaf y:=eq ▸ inc vc
  have eqv:D.atlas.leaf v=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vl
  have vh:h v=h x:=heights v vc
  have vd:h v<d:=by rw [vh];exact low.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have small:A*h v<η:=by
    have ht:h v<η/A:=by rw [vh];exact low.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp ht
  have far:S<‖P v‖:=vr ▸ (le_max_left _ _).trans_lt large
  obtain ⟨F,fv,all,order⟩:=draw v (D.atlas.leaf_subset_regular yr vl) far ⟨positive _ vl,vd⟩
  have inj:Injective F:=strict_height_order_after_one_turn_makes_the_full_finite_logarithmic_projection_rectangle_injective P h F (norm_pos_iff.mp (sp.trans far)) (fun z=>(all z).2.1) order
  refine ⟨v,vl,vr,F,F.continuous.isClosedEmbedding inj,fv,?_⟩
  intro z
  have member:F z∈D.atlas.leaf y:=eqv ▸ (all z).1
  exact ⟨member,(all z).2.1,positive _ member,(all z).2.2.trans_lt small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_fixed_positive_primary_leaf_approaching_a_nonzero_central_singularity_contains_arbitrarily_low_embedded_logarithmic_rectangles_of_every_prescribed_size_at_all_large_exact_radii
