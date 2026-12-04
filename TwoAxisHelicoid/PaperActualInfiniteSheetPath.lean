import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs
import TwoAxisHelicoid.PaperInfiniteSheetPathTransport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- An arbitrary compact path in a genuine leaf chart admits any prescribed finite
number of ordered continuous original sheet lifts, simultaneously. -/
theorem BlowdownRegularAtlas.infinitely_many_original_sheets_continue_along_path
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀γ:C(unitInterval,ℂ),(∀t,γ t∈Ω) →
        UnboundedHeightMultiplicity (l:Filter ℕ) (fun j b=>X (γ 0)+b • V (γ 0)∈range (fun p=>a j • coordinateToEuclidean (s.position p))) →
        ∀ε>0,∀k:ℕ,∀ᶠ j in (l:Filter ℕ),∃F:Fin k→C(unitInterval,ℝ),
          (∀t,StrictMono (fun q=>F q t)) ∧ ∀q t,|F q t|<ε ∧ X (γ t)+(F q t) • V (γ t)∈range (fun p=>a j • coordinateToEuclidean (s.position p)):=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op smooth geom γ within many
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let Z:=fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)
  let hit:=fun j (t:unitInterval) (b:ℝ)=>X (γ t)+b • V (γ t)∈range (Z j)
  have cont:=A.original_sheets_continue_along_any_path hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op smooth geom γ within
  have ord:=A.compact_sheet_transport_order_and_uniqueness hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op smooth geom
    (range γ) (isCompact_range γ.continuous) (by rintro z ⟨t,rfl⟩;exact within t)
  obtain ⟨d,dp,by_order⟩:=ord
  apply unbounded_height_multiplicity_transported hit cont _ many
  refine ⟨d,dp,?_⟩
  filter_upwards [by_order] with j h
  intro u v bounds hu hv
  exact (h γ (fun t=>mem_range_self t) u v u.continuous v.continuous bounds hu hv).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.infinitely_many_original_sheets_continue_along_path
