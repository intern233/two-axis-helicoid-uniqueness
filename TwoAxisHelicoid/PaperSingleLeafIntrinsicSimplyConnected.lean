import TwoAxisHelicoid.PaperSingleLeafOriginalRetractableDisk
import TwoAxisHelicoid.PaperFreeLoopContraction
import TwoAxisHelicoid.PaperActualLeafIntrinsicConnected

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The one-sided relatively closed single leaf is simply connected in its
intrinsic manifold topology. The approximating disks used in the proof come
from the original surface and stay in the chart of a common retraction. -/
theorem BlowdownRegularAtlas.one_sided_single_leaf_intrinsically_simply_connected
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
  obtain ⟨r,O,δ,dp,_,rcont,fix,around,event⟩ :=
    A.single_leaf_tracks_inside_retractable_original_disk finer reg regular hits outside N nc unit orth
      single positive shrinks m um above closedSide e ec (fun t => (γ t).mem_leaf)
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
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_single_leaf_intrinsically_simply_connected
