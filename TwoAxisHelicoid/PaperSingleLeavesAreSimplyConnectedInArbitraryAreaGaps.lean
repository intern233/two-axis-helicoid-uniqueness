import TwoAxisHelicoid.PaperSingleLeafOriginalEllipsoidFilling
import TwoAxisHelicoid.PaperFlattenedPhysicalBallsInHeightSlabs
import TwoAxisHelicoid.PaperCompactLoopsAvoidSingularHeightLayers
import TwoAxisHelicoid.PaperEveryNonzeroSingularityForcesPhysicalAreaConcentration
import TwoAxisHelicoid.PaperFreeLoopContraction
import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A single leaf in a gap of the actual physical area is intrinsically
simply connected. Each loop stays between two safe heights; a physical
ellipsoid cuts out an original filling disk that stays in this interval. -/
theorem BlowdownRegularAtlas.single_leaf_in_a_physical_height_gap_is_intrinsically_simply_connected
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (positive : ∀ j, 0 < a j) (shrinks : Tendsto a atTop (𝓝 0))
    (m : E3) (um : ‖m‖ = 1)
    {J:Set ℝ} (jc:IsClosed J) (zj:0∈J)
    (eq:areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ m y∈J})
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ i in atTop,∃ p:s.carrier,
      a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (avoids:∀ y∈A.leaf x,inner ℝ m y∉J)
    :
    letI := A.intrinsicLeafTopology reg
    SimplyConnectedSpace (IntrinsicBlowdownLeaf A x) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨A.intrinsicLeaf_pathConnected reg,?_⟩
  intro p γ
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let e : C(unitInterval,E3) := ⟨fun t => X (γ t),(A.intrinsicLeaf_position_continuous reg).comp γ.continuous⟩
  have ec : e 0 = e 1 := congrArg X (γ.source.trans γ.target.symm)
  have compact : IsCompact (range e) := isCompact_range e.continuous
  have inLeaf : range e ⊆ A.leaf x := by rintro _ ⟨t,rfl⟩; exact (γ t).mem_leaf
  obtain ⟨low,high,heights,safe⟩ := compact_heights_inside_closed_gap_interval
    (A.leaf_isConnected x).isPreconnected compact (range_nonempty e) inLeaf (innerSL ℝ m).continuous jc avoids
  obtain ⟨T,c,R,_,_,loopBall,closedBallSafe⟩ := compact_subset_of_open_height_slab_fits_in_physical_ellipsoid compact (range_nonempty e) um heights
  have margin : R < ‖c‖ := by
    by_contra! bad
    have zero : (0:E3) ∈ T ⁻¹' closedBall c R := by simpa using bad
    have forb := safe (closedBallSafe zero)
    exact forb (by simpa using zj)
  have closedHere (y:E3) (yc:y∈closure (A.leaf x)) (yb:T y∈closedBall c R) : y∈A.leaf x := by
    have hy : inner ℝ m y ∉ J := safe (closedBallSafe (show y ∈ T ⁻¹' closedBall c R from yb))
    have nm : y ∉ areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) := fun hit => hy ((Set.ext_iff.mp eq y).mp hit)
    have ns : y ∉ S := by
      intro sy
      have yn : y ≠ 0 := by rintro rfl; exact hy (by simpa using zj)
      have full := raw_nonzero_curvature_blowup_forces_physical_area_concentration s a positive shrinks yn (blowup y sy)
      exact nm (fun V hv => (full V hv).mono_left finer)
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside reg yc ns nm
  obtain ⟨r,O,δ,dp,_,rcont,fix,around,event⟩ :=
    A.single_leaf_tracks_inside_retractable_original_ellipsoid_disk finer reg regular hits outside N nc unit orth
      single positive shrinks e ec (fun t => (γ t).mem_leaf) T c R margin loopBall closedHere
  obtain ⟨j,D,homeo,α,hα,allD,near⟩ := event.exists
  let _ : ContractibleSpace complexUnitDisk :=
    (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,mem_ball_self zero_lt_one⟩
  let _ : ContractibleSpace D := homeo.contractibleSpace_iff.mpr inferInstance
  let d : C(D,E3) :=
    ⟨fun q => a j • coordinateToEuclidean (s.position q),
      (continuous_const (y:=a j)).smul
        ((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).comp continuous_subtype_val)⟩
  let β : C(D,IntrinsicBlowdownLeaf A x) :=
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
  let F : C(unitInterval × unitInterval,IntrinsicBlowdownLeaf A x) :=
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
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_in_a_physical_height_gap_is_intrinsically_simply_connected
