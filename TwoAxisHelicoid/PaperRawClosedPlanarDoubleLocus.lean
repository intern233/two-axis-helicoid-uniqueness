import TwoAxisHelicoid.PaperNonzeroSingularPlanes
import TwoAxisHelicoid.PaperClosureOfParallelPhysicalPlanes
import TwoAxisHelicoid.PaperRegularDoubleSheetsClosed
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The closed spatial support of all genuinely double points of an arbitrary
raw blowdown is exactly a closed family of parallel affine planes. All of
its regular points are genuinely double and all nonzero singularities lie
in this support, including those not known to be accumulation points. -/
theorem raw_closed_double_locus_is_exactly_a_closed_family_of_parallel_planes
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  (∃ x, HasDoubleNormalSheets s N a l S L x) →
    ∃ (n:E3) (T:Set ℝ), ‖n‖=1 ∧ IsClosed T ∧
      closure {x:E3|HasDoubleNormalSheets s N a l S L x}={y:E3|inner ℝ n y∈T} ∧
      (∀ y:E3, y∉S → (HasDoubleNormalSheets s N a l S L y ↔ inner ℝ n y∈T)) ∧
      (∀ o∈S, o≠0 → inner ℝ n o∈T) ∧
      ∀ y:E3, HasDoubleNormalSheets s N a l S L y →
        A.leaf y={z:E3|inner ℝ n z=inner ℝ n y} \ S := by
  rintro ⟨x,dx⟩
  let D:Set E3:={z:E3 | HasDoubleNormalSheets s N a l S L z}
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  obtain ⟨n,un,all⟩ := raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x dx.1 p dx
  have whole {u:E3} (du:HasDoubleNormalSheets s N a l S L u) :=
    all u du.1 (⟨u,A.mem_leaf_self u⟩:IntrinsicBlowdownLeaf A u) du
  have sub {u:E3} (du:HasDoubleNormalSheets s N a l S L u) : A.leaf u⊆D := by
    intro w hw
    exact (A.double_sheet_equiv_throughout_actual_leaf hN_cont hN_unit hN_perp finer regular hits outside hw).mp du
  obtain ⟨T,tc,eq⟩ := closure_of_planes_with_one_normal un (D:=D) (by
    intro u du v ev
    exact closure_mono (sub du) ((Set.ext_iff.mp (whole du).2.1 v).mpr ev))
  refine ⟨n,T,un,tc,eq,?_,?_,fun y h=>(whole h).1⟩
  · intro y ns
    refine ⟨fun h=>(Set.ext_iff.mp eq y).mp (subset_closure (s:=D) h),?_⟩
    intro h
    have cy : y∈closure D := (Set.ext_iff.mp eq y).mpr h
    have yl:y∈L := closure_minimal (fun z (hz:z∈D)=>hz.1.1) A.closedL cy
    exact hasDoubleNormalSheets_of_mem_closure_at_regular_point finer ⟨yl,ns⟩ cy
  · intro o so nz
    obtain ⟨D',⟨⟨u,ur,rfl⟩,disk⟩,_⟩ := raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
      s a shrinks finer A blowup regular hits outside so nz
    have leafD := raw_removable_leaf_double_throughout s hN_cont hN_unit hN_perp a shrinks finer A
      blowup regular hits outside so nz ur disk
    let q:RemovableLeafPoint (A.leaf u) S:=⟨o,Or.inr ⟨so,disk⟩⟩
    have oc:o∈closure D:=closure_mono leafD (A.filled_leaf_position_mem_regular_closure q)
    exact (Set.ext_iff.mp eq o).mp oc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_closed_double_locus_is_exactly_a_closed_family_of_parallel_planes
