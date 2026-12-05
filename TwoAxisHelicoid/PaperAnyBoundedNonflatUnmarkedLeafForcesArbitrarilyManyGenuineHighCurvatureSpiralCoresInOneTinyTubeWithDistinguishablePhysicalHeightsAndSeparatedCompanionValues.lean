import TwoAxisHelicoid.PaperEveryPrescribedRealCompanionHeightIntervalOccursExactlyAlongOneOriginalMaterialPathConfinedToAnySpecifiedSmallBallAboutTheSameSingularity
import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnyUnmarkedOriginalBlowdownHasANonzeroGenuineFaceSingularityWhereTheEntireRealLineOfTrueMaterialCompanionDifferencesIsAttained
import TwoAxisHelicoid.PaperOriginalMaterialCoresOnArbitraryFlatSingularLevelsHaveGloballyAlignedGraphsAndTrueHorizontalShortPaths
import TwoAxisHelicoid.PaperAwayFromTheOriginEveryScaledOriginalShortPathControlsConjugate
import TwoAxisHelicoid.PaperRawImageUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- Distinct companion labels give genuinely different physical positions, in the same arbitrarily small ball about a nonzero flat face point. The displacement of every sufficiently separated pair of labels makes a definite angle with the horizontal plane. -/
theorem every_bounded_nonflat_unmarked_leaf_forces_simultaneous_high_curvature_graph_cores_separated_in_true_companion_value_and_in_a_fixed_physical_vertical_cone
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let F:=fun i (p:s.carrier)=>a i • s.position p
    let κ:=fun i=>surfaceCurvatureScale (F i)
    ∃x∈S,inner ℝ x n≠0 ∧ x≠0 ∧ IsFlatBlowdownPlane A n (inner ℝ x n) ∧ ∃Q:s.carrier→Fin 3→ℝ,
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Q p)
    ∀m:ℕ,3≤ m → ∃σ L₀ b c β:ℝ,0<σ ∧ σ≤1/1000 ∧ 0<L₀ ∧ 0<b ∧ 0<c ∧ 0<β ∧
      ∀d>0,∀H T:ℝ,∀ᶠ i in (l:Filter ℕ),∃u:s.carrier,∃v:Icc (0:ℝ) T→s.carrier,
      (∀y:Icc (0:ℝ) T,X i (v y)∈ball x d ∧ H<κ i (v y) ∧ 0<κ i (v y) ∧
        |inner ℝ (Y i (v y)-Y i u) n-y.val|<d ∧ Nonempty (OriginalAnchoredBlowupGraph (X i) (F i) (v y) (c/κ i (v y)) L₀ m σ b)) ∧
      ∀y z:Icc (0:ℝ) T,3*d< |y.val-z.val| → β*dist (X i (v y)) (X i (v z))< |inner ℝ (X i (v y)-X i (v z)) n|:=by
  intro X F κ
  obtain ⟨x,xs,height,nz,flat,K,Q,_,kc,_,_,_,full,gaps⟩:=a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity s finer sh A blow regular hits outside central yr gap bound
  obtain ⟨ν,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  refine ⟨x,xs,height,nz,flat,Q,?_⟩
  intro Y m turns
  obtain ⟨σ,L₀,b,c,r,β,sp,sm,lp,bp,cp,rp,βp,event⟩:=original_material_samples_on_any_flat_singular_level_reach_globally_aligned_multigraphs_and_all_true_equatorial_curvature_copies s normal finer A blow regular hits outside nz xs rfl flat sh m turns 1 zero_lt_one
  refine ⟨σ,L₀,b,c,β,sp,sm,lp,bp,cp,βp,?_⟩
  intro d dp H T
  let t:=min (min (d/4) (‖x‖/24)) (r/8)
  have xp:=norm_pos_iff.mpr nz
  have tp:0<t:=lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have td:t≤d/4:=(min_le_left _ _).trans (min_le_left _ _)
  have tx:t≤‖x‖/24:=(min_le_left _ _).trans (min_le_right _ _)
  have tr:t≤r/8:=min_le_right _ _
  obtain ⟨h,hp,use⟩:=event t tp H
  have ht:0< min h t:=lt_min hp tp
  have xh:min h t<‖x‖:=by linarith only [min_le_right h t,tx,xp]
  have levels:=every_prescribed_interval_of_relative_actual_companion_heights_is_realized_exactly_on_one_flow_of_material_points_in_any_small_ball_around_the_same_nonzero_singularity s kc (fun p u off dx=>⟨(full p u off dx).1,fun v=>((full p u off dx).2 v).2.le⟩) A.positive sh finer nz (blow x xs) gaps (min h t) ht xh T
  have control:=scaled_original_end_companion_short_path_control_near_nonzero_point s kc Q (fun p u off dx=>⟨(full p u off dx).1,fun v=>((full p u off dx).2 v).2.le⟩) sh x (r:=‖x‖/4) (by linarith only [xp])
  filter_upwards [levels,use,control.filter_mono finer] with i path build short
  obtain ⟨u,w,γ,stay,values⟩:=path
  let P:=fun v:s.carrier=>inner ℝ (Y i v-Y i u) n
  have choose(y:Icc (0:ℝ) T):∃v:s.carrier,dist (X i v) x<2*t ∧ H<κ i v ∧ 0<κ i v ∧ |P v-y.val|<d ∧ Nonempty (OriginalAnchoredBlowupGraph (X i) (F i) v (c/κ i v) L₀ m σ b) ∧
      ∀z:s.carrier,κ i v≤κ i z → dist (X i z) (X i v)<r → |inner ℝ (X i z-X i v) n|≤β*dist (X i z) (X i v) → HasShortPhysicalPath (X i) v z t:=by
    obtain ⟨j,eq⟩:=values y.val y.property
    let p:=γ j
    have near:=mem_ball.mp (stay j)
    change dist (X i p) x< min h t at near
    obtain ⟨v,G,pv,hi,kp,_,capture⟩:=build p (mem_ball.mpr (near.trans_le (min_le_left _ _)))
    have close:dist (X i p) x<t:=near.trans_le (min_le_right _ _)
    have gapQ:dist (Y i v) (Y i p)≤t:=short p v t (by linarith only [close,tx,xp]) (by linarith only [tx,xp]) pv
    have eq':inner ℝ (Y i p-Y i u) n=y.val:=eq
    have transform:P v-y.val=inner ℝ (Y i v-Y i p) n:=by dsimp only [P];rw [←eq',←inner_sub_left];congr 1;abel
    have e:=abs_real_inner_le_norm (Y i v-Y i p) n
    rw [central.1,mul_one,←dist_eq_norm] at e
    exact ⟨v,by linarith only [dist_triangle (X i v) (X i p) x,pv.dist_le,close],hi,kp,transform ▸ (e.trans gapQ).trans_lt (by linarith only [td,dp]),⟨G⟩,capture⟩
  choose v pv using choose
  refine ⟨u,v,fun y=>⟨mem_ball.mpr ((pv y).1.trans (by linarith only [td,dp])),(pv y).2.1,(pv y).2.2.1,(pv y).2.2.2.1,(pv y).2.2.2.2.1⟩,?_⟩
  have step(y z:Icc (0:ℝ) T)(order:κ i (v y)≤κ i (v z))(flatChord:|inner ℝ (X i (v z)-X i (v y)) n|≤β*dist (X i (v z)) (X i (v y))):|y.val-z.val|≤3*d:=by
    have near:dist (X i (v z)) (X i (v y))<r:=by have tri:=dist_triangle_right (X i (v z)) (X i (v y)) x;linarith only [tri,(pv y).1,(pv z).1,tr,rp]
    have walk:=(pv y).2.2.2.2.2 _ order near flatChord
    have small:=short (v y) (v z) t (by linarith only [(pv y).1,tx,xp]) (by linarith only [tx,xp]) walk
    change dist (Y i (v z)) (Y i (v y))≤t at small
    rw [dist_comm,dist_eq_norm] at small
    have e:=abs_real_inner_le_norm (Y i (v y)-Y i (v z)) n
    have sub:P (v y)-P (v z)=inner ℝ (Y i (v y)-Y i (v z)) n:=by dsimp only [P];rw [←inner_sub_left];congr 1;abel
    rw [central.1,mul_one,←sub] at e
    have cv:=abs_le.mp (e.trans small)
    have gy:=abs_lt.mp (pv y).2.2.2.1
    have gz:=abs_lt.mp (pv z).2.2.2.1
    rw [abs_le]
    constructor <;> linarith only [cv.1,cv.2,gy.1,gy.2,gz.1,gz.2,td,dp]
  intro y z sep
  by_contra! bad
  rcases le_total (κ i (v z)) (κ i (v y)) with order|order
  · exact sep.not_ge (abs_sub_comm y.val z.val ▸ step z y order bad)
  · have flip:|inner ℝ (X i (v z)-X i (v y)) n|=|inner ℝ (X i (v y)-X i (v z)) n|:=by rw [←neg_sub,inner_neg_left,abs_neg]
    exact sep.not_ge (step y z order (by rw [flip,dist_comm];exact bad))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_nonflat_unmarked_leaf_forces_simultaneous_high_curvature_graph_cores_separated_in_true_companion_value_and_in_a_fixed_physical_vertical_cone
