import TwoAxisHelicoid.PaperActualOriginalTracksSingleLeafLoops
import TwoAxisHelicoid.PaperSingleLeafCompactFillingRetraction
import TwoAxisHelicoid.PaperOffOriginBallDiskComponents
import TwoAxisHelicoid.PaperCompactHalfspaceBall
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A free loop of the relatively closed, one-sided single leaf can be tracked on
a topological disk in the original surface.  Its whole scaled image, together
with small Euclidean balls about the limit loop, is in one smooth retraction chart. -/
theorem BlowdownRegularAtlas.single_leaf_tracks_inside_retractable_original_disk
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
    (above : ∀ y ∈ A.leaf x, 0 < inner ℝ y m)
    (closedSide : ∀ y ∈ closure (A.leaf x), 0 < inner ℝ y m → y ∈ A.leaf x)
    (γ : C(unitInterval,E3)) (closed : γ 0 = γ 1) (leaf : ∀ t, γ t ∈ A.leaf x) :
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
  obtain ⟨c,R,_,loopBall,ballSide⟩ :=
    compact_subset_open_halfspace_in_ball_with_closed_ball_inside compactLoop m um
      (by rintro _ ⟨t,rfl⟩; exact above _ (leaf t))
  have margin : R < ‖c‖ := by
    by_contra! h
    have belongs : (0:E3) ∈ closedBall c R := by simpa using h
    have pos := ballSide belongs
    simp at pos
  obtain ⟨r,O,U,Oopen,Uopen,near,contained,rcont,fix,capture⟩ :=
    A.single_leaf_retracts_compact_original_fillings finer reg regular hits outside N nc unit orth
      single (closedBall c R) (isCompact_closedBall c R)
      (fun y hy => closedSide y hy.2 (ballSide hy.1))
  have inside : range γ ⊆ ball c R ∩ U := by
    rintro _ ⟨t,rfl⟩
    have h := loopBall (mem_range_self t)
    exact ⟨h,near ⟨ball_subset_closedBall h,leaf t⟩⟩
  obtain ⟨δ,dp,thick⟩ := compactLoop.exists_thickening_subset_open (isOpen_ball.inter Uopen) inside
  have around (t : unitInterval) : ball (γ t) δ ⊆ ball c R ∩ U := by
    intro y hy
    apply thick
    exact mem_thickening_iff.mpr ⟨γ t,mem_range_self t,hy⟩
  refine ⟨r,O,δ,dp,Oopen,rcont.continuousOn,fix,fun t y hy => contained ((around t hy).2),?_⟩
  have tracks := A.original_surface_uniformly_tracks_closed_leaf_loops finer reg regular hits outside
    N nc unit orth single γ closed leaf δ dp
  have disks := actual_off_origin_ball_eventually_has_disk_components s a positive shrinks c R margin
  filter_upwards [tracks,finer disks,finer capture] with j track disk cap
  obtain ⟨α,hα,closeα⟩ := track
  let D := connectedComponentIn (scaled j ⁻¹' ball c R) (α 0)
  have inBU (t : unitInterval) : scaled j (α t) ∈ ball c R ∩ U := around t (closeα t)
  have inD : range α ⊆ D :=
    (isPreconnected_range α.continuous).subset_connectedComponentIn (mem_range_self 0)
      (by rintro _ ⟨t,rfl⟩; exact (inBU t).1)
  let H := scaled j '' D
  have hconn : IsPreconnected H := isPreconnected_connectedComponentIn.image _ (cont j).continuousOn
  have within : H ⊆ closedBall c R := by
    rintro _ ⟨q,hq,rfl⟩
    exact ball_subset_closedBall (connectedComponentIn_subset (scaled j ⁻¹' ball c R) (α 0) hq)
  have allD := cap H hconn within (image_subset_range _ _) ⟨_, ⟨_,inD (mem_range_self 0),rfl⟩,(inBU 0).2⟩
  let lift : C(unitInterval,D) := ⟨fun t => ⟨α t,inD (mem_range_self t)⟩,α.continuous.subtype_mk _⟩
  obtain ⟨homeo⟩ := disk (α 0) (inBU 0).1
  exact ⟨D,homeo,lift,Subtype.ext hα,fun q hq => allD ⟨q,hq,rfl⟩,closeα⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_tracks_inside_retractable_original_disk
