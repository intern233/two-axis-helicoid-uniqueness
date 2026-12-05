import TwoAxisHelicoid.PaperActualOriginalTracksSingleLeafLoops
import TwoAxisHelicoid.PaperSingleLeafCompactFillingRetraction
import TwoAxisHelicoid.PaperOffOriginPhysicalEllipsoidDiskComponents
import TwoAxisHelicoid.PaperCompactHalfspaceBall
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A loop inside an ellipsoid of relative closedness is tracked by an
original disk lying completely in a retraction neighborhood of the single leaf. -/
theorem BlowdownRegularAtlas.single_leaf_tracks_inside_retractable_original_ellipsoid_disk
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
    (γ : C(unitInterval,E3)) (closed : γ 0 = γ 1) (leaf : ∀ t, γ t ∈ A.leaf x)
    (T : E3 ≃L[ℝ] E3) (c : E3) (R : ℝ) (margin : R < ‖c‖)
    (loopBall : range γ ⊆ T ⁻¹' ball c R)
    (closedHere : ∀ y ∈ closure (A.leaf x), T y ∈ closedBall c R → y ∈ A.leaf x) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
    ∃ (r : E3 → IntrinsicBlowdownLeaf A x) (O : Set E3) (δ : ℝ),
      0 < δ ∧ IsOpen O ∧ ContinuousOn r O ∧ (∀ q, X q ∈ O → r (X q) = q) ∧
      (∀ t, ball (γ t) δ ⊆ O) ∧
      ∀ᶠ j in (l : Filter ℕ), ∃ (D : Set s.carrier) (_ : D ≃ₜ complexUnitDisk)
        (α : C(unitInterval,D)), α 0 = α 1 ∧
        (∀ q ∈ D, a j • coordinateToEuclidean (s.position q) ∈ O) ∧
        ∀ t, dist (a j • coordinateToEuclidean (s.position (α t))) (γ t) < δ := by
  let := A.intrinsicLeafTopology reg
  let := A.intrinsicLeafChartedSpace reg
  let scaled (j : ℕ) (q : s.carrier) : E3 := a j • coordinateToEuclidean (s.position q)
  have cont (j : ℕ) : Continuous (scaled j) := by
    change Continuous (fun q : s.carrier => a j • coordinateToEuclidean (s.position q))
    exact (continuous_const (y:=a j)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have compactLoop : IsCompact (range γ) := isCompact_range γ.continuous
  let B := T ⁻¹' ball c R
  let K := T ⁻¹' closedBall c R
  have bk : B ⊆ K := preimage_mono ball_subset_closedBall
  have komp : IsCompact K := T.toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall c R)
  have op : IsOpen B := isOpen_ball.preimage T.continuous
  obtain ⟨r,O,U,Oopen,Uopen,near,contained,rcont,fix,capture⟩ :=
    A.single_leaf_retracts_compact_original_fillings finer reg regular hits outside N nc unit orth
      single K komp (fun y hy => closedHere y hy.2 hy.1)
  have inside : range γ ⊆ B ∩ U := by
    rintro _ ⟨t,rfl⟩
    have h := loopBall (mem_range_self t)
    exact ⟨h,near ⟨bk h,leaf t⟩⟩
  obtain ⟨δ,dp,thick⟩ := compactLoop.exists_thickening_subset_open (op.inter Uopen) inside
  have around (t : unitInterval) : ball (γ t) δ ⊆ B ∩ U := by
    intro y hy
    apply thick
    exact mem_thickening_iff.mpr ⟨γ t,mem_range_self t,hy⟩
  refine ⟨r,O,δ,dp,Oopen,rcont.continuousOn,fix,fun t y hy => contained ((around t hy).2),?_⟩
  have tracks := A.original_surface_uniformly_tracks_closed_leaf_loops finer reg regular hits outside
    N nc unit orth single γ closed leaf δ dp
  have disks := actual_off_origin_ellipsoid_eventually_has_disk_components s T a positive shrinks c R margin
  filter_upwards [tracks,finer disks,finer capture] with j track disk cap
  obtain ⟨α,hα,closeα⟩ := track
  let D := connectedComponentIn (scaled j ⁻¹' B) (α 0)
  have inBU (t : unitInterval) : scaled j (α t) ∈ B ∩ U := around t (closeα t)
  have inD : range α ⊆ D :=
    (isPreconnected_range α.continuous).subset_connectedComponentIn (mem_range_self 0)
      (by rintro _ ⟨t,rfl⟩; exact (inBU t).1)
  let H := scaled j '' D
  have hconn : IsPreconnected H := isPreconnected_connectedComponentIn.image _ (cont j).continuousOn
  have within : H ⊆ K := by
    rintro _ ⟨q,hq,rfl⟩
    exact bk (connectedComponentIn_subset (scaled j ⁻¹' B) (α 0) hq)
  have allD := cap H hconn within (image_subset_range _ _) ⟨_, ⟨_,inD (mem_range_self 0),rfl⟩,(inBU 0).2⟩
  let lift : C(unitInterval,D) := ⟨fun t => ⟨α t,inD (mem_range_self t)⟩,α.continuous.subtype_mk _⟩
  have disk0 : Nonempty (D ≃ₜ complexUnitDisk) := by
    have inB : a j • T (coordinateToEuclidean (s.position (α 0))) ∈ ball c R := by
      simpa only [B,scaled,mem_preimage,map_smul] using (inBU 0).1
    have eqSet : scaled j ⁻¹' B = (fun q=>a j • T (coordinateToEuclidean (s.position q))) ⁻¹' ball c R := by
      ext q
      change T (a j • coordinateToEuclidean (s.position q)) ∈ ball c R ↔ _
      rw [map_smul]
      rfl
    change Nonempty (connectedComponentIn (scaled j ⁻¹' B) (α 0) ≃ₜ complexUnitDisk)
    rw [eqSet]
    exact disk (α 0) inB
  obtain ⟨homeo⟩ := disk0
  exact ⟨D,homeo,lift,Subtype.ext hα,fun q hq => allD ⟨q,hq,rfl⟩,closeα⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_tracks_inside_retractable_original_ellipsoid_disk
