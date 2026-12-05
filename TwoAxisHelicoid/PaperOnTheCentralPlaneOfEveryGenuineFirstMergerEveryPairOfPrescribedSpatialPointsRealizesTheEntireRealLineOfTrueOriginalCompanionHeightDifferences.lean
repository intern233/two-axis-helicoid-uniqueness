import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
import TwoAxisHelicoid.PaperAnyUnboundedAboveNonflatLeafOfAnUnmarkedOriginalBlowdownRealizesEveryRealMaterialCompanionDifferenceAtEveryPairOfPointsOfItsHighestActualPlane
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A first-merger always has one genuine gap touching its central plane.
Both possible height ranges of a leaf in that gap give all companion
differences at every ordered pair on the central face. -/
theorem on_every_central_plane_of_every_actual_first_merger_all_original_companion_height_differences_are_realized_at_every_prescribed_pair_of_spatial_points
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
      Continuous (coordinateToEuclidean ∘ R) ∧ (∀q,‖coordinateToEuclidean (R q)‖=1) ∧
      (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∀x:E3,inner ℝ x m=0→∀z:E3,inner ℝ z m=0→∀t:ℝ,
        ∃p b:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun i=>X i (b i)) (D.l:Filter ℕ) (𝓝 z) ∧
          Tendsto (fun i=>inner ℝ (a i • coordinateToEuclidean (Y (p i))-a i • coordinateToEuclidean (Y (b i))) m) (D.l:Filter ℕ) (𝓝 t) := by
  intro X
  obtain ⟨K,Y,R,kc,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨n,sign,cn,w,_,_,_,H,hp,gap,_,support⟩:=every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact D flat
  obtain ⟨d,dp,dh,each⟩:=support 1 zero_lt_one
  obtain ⟨y,yr,_,height⟩:=each (d/2) ⟨half_pos dp,half_lt_self dp⟩
  have pos:0< inner ℝ y n:=height ▸ half_pos dp
  have low:inner ℝ y n<H:=height ▸ (half_lt_self dp).trans_le dh
  have nongap:=gap (inner ℝ y n) ⟨pos,low⟩
  let Q:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
  have all:∀x:E3,inner ℝ x n=0→∀z:E3,inner ℝ z n=0→∀t:ℝ,
      ∃p b:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 x) ∧
        Tendsto (fun i=>X i (b i)) (D.l:Filter ℕ) (𝓝 z) ∧ Tendsto (fun i=>inner ℝ (Q i (p i)-Q i (b i)) n) (D.l:Filter ℕ) (𝓝 t):=by
    by_cases above:∀T:ℝ,∃z∈D.atlas.leaf y,T< inner ℝ z n
    · obtain ⟨c,cp,cy,fc,_,pairs⟩:=every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn yr nongap above K Y R kc rc ru ro law
      have zero:c=0:=le_antisymm (le_of_not_gt (fun cc=>gap c ⟨cc,cy.trans low⟩ fc)) cp
      subst c
      exact pairs
    push Not at above
    obtain ⟨B,maximal⟩:=above
    have positive:∀z∈D.atlas.leaf y,0< inner ℝ z n:=by
      rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn yr pos.ne' with plus|minus
      · exact plus
      · exact False.elim (pos.not_gt (minus y (D.atlas.mem_leaf_self y)))
    have bound:∃A:ℝ,∀z∈D.atlas.leaf y,|inner ℝ z n|≤A:=⟨B,fun z hz=>by rw [abs_of_pos (positive _ hz)];exact maximal z hz⟩
    obtain ⟨u,_,v,_,fu,_,between,miss,pairs⟩:=every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside cn yr nongap bound K Y R kc rc ru ro law
    have bottom:inner ℝ u n=0:=by
      refine le_antisymm (le_of_not_gt (fun cc=>gap _ ⟨cc,between.1.trans low⟩ fu)) (le_of_not_gt ?_)
      exact fun below=>miss 0 ⟨below,pos.trans between.2⟩ cn
    exact fun x hx z hz t=>pairs x (Or.inl (hx.trans bottom.symm)) z (Or.inl (hz.trans bottom.symm)) t
  refine ⟨K,Y,R,kc,rc,ru,ro,law,?_⟩
  intro x hx z hz t
  rcases sign with rfl|sg
  · exact all x hx z hz t
  · obtain ⟨p,b,px,bz,dif⟩:=all x (by rw [sg,inner_neg_right,hx,neg_zero]) z (by rw [sg,inner_neg_right,hz,neg_zero]) (-t)
    refine ⟨p,b,px,bz,?_⟩
    simpa only [sg,inner_neg_right,neg_neg,Q] using dif.neg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_central_plane_of_every_actual_first_merger_all_original_companion_height_differences_are_realized_at_every_prescribed_pair_of_spatial_points
