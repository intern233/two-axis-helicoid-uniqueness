import TwoAxisHelicoid.PaperEveryClosedMaterialTrackedLoopOfARemoteSecondaryLeafInARelativelyClosedEllipsoidalWindowHasAGenuineOriginalDiskFillingCapturedInsideOneSmoothRetraction
import TwoAxisHelicoid.PaperSingleLeafIntrinsicSimplyConnected
import TwoAxisHelicoid.PaperFlattenedPhysicalBallsInHeightSlabs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A relatively closed true material leaf confined between two parallel
levels is intrinsically simply connected. The original disk fills in a
thin physical ellipsoid that stays strictly inside the open slab. -/
theorem SecondaryBlowdownAtlas.a_spatially_open_secondary_leaf_whose_loops_have_closed_original_tracks_is_simply_connected_if_relatively_closed_in_an_open_height_slab
    {s:PaperSurface}{centers:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}{S:Set E3}
    (A:SecondaryBlowdownAtlas s centers (fun i=>a i/t i) l S (secondaryMaterialTrace s centers (fun i=>a i/t i) l))
    {x:E3}(reg:x∈secondaryMaterialTrace s centers (fun i=>a i/t i) l\S)
    (emb:letI:=A.intrinsicLeafTopology reg;IsEmbedding (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)))
    (nearLeaf:∀y∈A.leaf x,A.leaf x∈𝓝[secondaryMaterialTrace s centers (fun i=>a i/t i) l] y)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(nz:w≠0)(ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (centers i))) (l:Filter ℕ) (𝓝 w))
    (tracks:∀γ:C(unitInterval,E3),γ 0=γ 1 → (∀u,γ u∈A.leaf x) → ∀ε>0,
      ∀ᶠ i in (l:Filter ℕ),∃α:C(unitInterval,s.carrier),α 0=α 1 ∧
        ∀u,dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i/t i) (α u))) (γ u)<ε)
    (n:E3)(unit:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (closedSide:∀y∈closure (A.leaf x),inner ℝ n y∈Ioo lo hi → y∈A.leaf x):
    letI:=A.intrinsicLeafTopology reg
    SimplyConnectedSpace (IntrinsicSecondaryLeaf A x) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨A.intrinsicLeaf_pathConnected reg,?_⟩
  intro p γ
  let X := IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let e : C(unitInterval,E3) := ⟨fun t => X (γ t),(A.intrinsicLeaf_position_continuous reg).comp γ.continuous⟩
  have ec : e 0 = e 1 := congrArg X (γ.source.trans γ.target.symm)
  let K:=range e
  let H:=innerSL ℝ n
  have cp:IsCompact K:=isCompact_range e.continuous
  have ne:K.Nonempty:=⟨e 0,mem_range_self _⟩
  obtain ⟨p,pk,minimum⟩:=cp.exists_isMinOn ne H.continuous.continuousOn
  obtain ⟨q,qk,maximum⟩:=cp.exists_isMaxOn ne H.continuous.continuousOn
  have good(y:E3)(ky:y∈K):H y∈Ioo lo hi:=by obtain ⟨v,rfl⟩:=ky;exact inside _ (γ v).mem_leaf
  let lo':=(lo+H p)/2
  let hi':=(hi+H q)/2
  have lLow:lo<lo':=by dsimp [lo'];linarith only [(good p pk).1]
  have lowp:lo'<H p:=by dsimp [lo'];linarith only [(good p pk).1]
  have hHigh:hi'<hi:=by dsimp [hi'];linarith only [(good q qk).2]
  have qhigh:H q<hi':=by dsimp [hi'];linarith only [(good q qk).2]
  have ins(y:E3)(ky:y∈K):inner ℝ n y∈Ioo lo' hi':=⟨lowp.trans_le (minimum ky),lt_of_le_of_lt (maximum ky) qhigh⟩
  obtain ⟨T,c,R,_,_,within,shell⟩:=compact_subset_of_open_height_slab_fits_in_physical_ellipsoid cp ne unit ins
  obtain ⟨r,O,δ,dp,_,rcont,fix,around,event⟩:=
    A.a_closed_material_tracked_secondary_loop_in_a_relatively_closed_ellipsoid_has_a_genuine_original_disk_inside_one_retaining_retraction reg emb nearLeaf ap tp az tz nz ow tracks e ec
      (fun v=>(γ v).mem_leaf) T c R within (fun y cy byK=>closedSide y cy ⟨lLow.trans_le (shell byK).1,lt_of_le_of_lt (shell byK).2 hHigh⟩)
  obtain ⟨j,D,homeo,α,hα,allD,near⟩ := event.exists
  let _ : ContractibleSpace complexUnitDisk :=
    (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,mem_ball_self zero_lt_one⟩
  let _ : ContractibleSpace D := homeo.contractibleSpace_iff.mpr inferInstance
  let d : C(D,E3) :=
    ⟨fun q=>coordinateToEuclidean (centeredCurvatureDilation s.position (centers j) (a j/t j) q),by
      dsimp only [centeredCurvatureDilation]
      have cont:Continuous (fun q:D=>s.position q.val-s.position (centers j)):=(s.closedEmbedding.continuous.comp continuous_subtype_val).sub continuous_const
      exact coordinateToEuclidean.continuous.comp ((continuous_const (y:=a j/t j)).smul cont)⟩
  let β : C(D,IntrinsicSecondaryLeaf A x) :=
    ⟨fun q => r (d q),rcont.comp_continuous d.continuous (fun q => allD q q.property)⟩
  let αpath : Path (α 0) (α 0) := ⟨α,rfl,hα.symm⟩
  let κ := αpath.map β.continuous
  have κnull : κ.Homotopic (Path.refl (β (α 0))) :=
    (SimplyConnectedSpace.paths_homotopic αpath (Path.refl (α 0))).map β
  let G (z : unitInterval × unitInterval) :=
    e z.2 + (z.1 : ℝ) • (d (α z.2) - e z.2)
  have gc : Continuous G := by unfold G; fun_prop
  have go (z : unitInterval × unitInterval) : G z ∈ O := by
    apply around z.2
    rw [mem_ball,dist_eq_norm]
    change ‖e z.2 + (z.1:ℝ) • (d (α z.2)-e z.2) - e z.2‖ < δ
    rw [add_sub_cancel_left,norm_smul_of_nonneg z.1.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2)
      (by simpa [d,dist_eq_norm] using near z.2)
  let F : C(unitInterval × unitInterval,IntrinsicSecondaryLeaf A x) :=
    ⟨fun z => r (G z),rcont.comp_continuous gc go⟩
  apply based_nullhomotopy_of_free_homotopy_to_null γ κ κnull F
  · intro t
    change r (e t + ((0:unitInterval):ℝ) • (d (α t) - e t)) = γ t
    change r (e t + (0:ℝ) • (d (α t) - e t)) = γ t
    rw [zero_smul, add_zero]
    exact fix (γ t) (around t (mem_ball_self dp))
  · intro t
    change r (e t + ((1:unitInterval):ℝ) • (d (α t) - e t)) = r (d (α t))
    simp
  · intro t
    change r (e 0 + (t:ℝ) • (d (α 0) - e 0)) = r (e 1 + (t:ℝ) • (d (α 1) - e 1))
    rw [ec,hα]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_spatially_open_secondary_leaf_whose_loops_have_closed_original_tracks_is_simply_connected_if_relatively_closed_in_an_open_height_slab
