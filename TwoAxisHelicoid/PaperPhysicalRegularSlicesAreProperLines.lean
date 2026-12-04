import TwoAxisHelicoid.PaperSingleFilledProperAwayFromOtherLeaves
import TwoAxisHelicoid.PaperAllRegularSignedHeightLines
import TwoAxisHelicoid.PaperFilledLeafActualAnalyticHeightPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Filter Metric Set Function Topology Bornology
open scoped Topology ContDiff RealInnerProductSpace

/-- Outside countably many fixed height values, every component of a
horizontal section between parallel double planes has a parametrization
by the whole real line whose physical image is closed and proper. The
actual conormal primitive is a global coordinate on each such line. -/
theorem BlowdownRegularAtlas.single_filled_generic_physical_slices_are_proper_lines
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y∈L, ∀ V∈𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y∉L, ∃ V∈𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x∈L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖=1)
    (orth : ∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0)
    (single : ∀ y∈A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (shrinks : Tendsto a atTop (𝓝 0))
    (n : E3) (singularZero : ∀ y∈S, inner ℝ y n = 0)
    (doublePlanes : ∀ y, HasDoubleNormalSheets s N a l S L y →
      A.leaf y = {w : E3 | inner ℝ w n = inner ℝ y n} \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∃ h : FilledLeafExactConormal (A.leaf x) S, ∃ B : Set ℝ, B.Countable ∧
      ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n) ⁻¹' {c},
        let D := connectedComponent p
        let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
        IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
          ∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := A.removableLeaf_hausdorff finer regular xr
  let _ := (A.removableLeaf_connected_countable finer regular xr).1
  let _ := (A.removableLeaf_connected_countable finer regular xr).2.2
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let m := surfaceCartesianEquiv n
  let H := fun y : E3 => inner ℝ y n
  let u := H ∘ X
  have coord (y : E3) : m ⬝ᵥ surfaceCartesianEquiv y = H y := by
    rw [←disk_cartesian_inner]
    exact real_inner_comm y n
  obtain ⟨h⟩ := A.single_leaf_filled_exact_conormal finer regular hits outside xr N nc unit orth single shrinks
  let v := fun q => m ⬝ᵥ h.primitive q
  have same : (fun q : RemovableLeafPoint (A.leaf x) S => m ⬝ᵥ q.cartesian) = u := funext (fun q => coord q.position)
  have actual := A.filled_leaf_actual_signed_height_pairs finer regular xr h m
  rw [same] at actual
  obtain ⟨B,count,lines⟩ := actual.countable_exceptions_all_lines
  refine ⟨h,insert 0 B,count.insert _,?_⟩
  intro c away p D V
  have nz : c≠0 := fun eq => away (eq.symm ▸ mem_insert _ _)
  have cb : c∉B := fun t => away (mem_insert_of_mem _ t)
  obtain ⟨ve,vc,⟨e⟩⟩ := lines c cb p
  refine ⟨ve,vc,e,?_⟩
  have hpc : H p.val.position = c := p.property
  let W := {y : E3 | H y = c}
  have cw : IsClosed W := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have dis : Disjoint W S := disjoint_left.mpr (fun y yw ys => nz ((show H y=c from yw).symm.trans (singularZero y ys)))
  have nodouble (y : E3) (yw : y∈W) (off : y∉A.leaf x) : ¬ HasDoubleNormalSheets s N a l S L y := by
    intro dy
    have ps : p.val.position∉S := disjoint_left.mp dis hpc
    have onX := p.val.lies.resolve_right (fun hp => ps hp.1)
    have py : p.val.position∈A.leaf y := (doublePlanes y dy).symm ▸ ⟨hpc.trans (show H y=c from yw).symm,ps⟩
    rcases A.leaf_eq_or_disjoint x y with eq|no
    · exact off (eq.symm ▸ A.mem_leaf_self y)
    · exact disjoint_left.mp no onX py
  have properSlice := A.single_filled_restriction_proper_away_from_spatial_exceptions finer regular hits xr N nc unit orth single W cw dis nodouble
  have prop : IsProperMap (fun t => (e t).val.val.position) :=
    (properSlice.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isProperMap).comp e.isProperMap
  have inj : Injective (fun t => (e t).val.val.position) := fun a b eq => e.injective (Subtype.ext (Subtype.ext (RemovableLeafPoint.ext eq)))
  exact ⟨IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨prop.continuous,inj,prop.isClosedMap⟩,prop⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_filled_generic_physical_slices_are_proper_lines
