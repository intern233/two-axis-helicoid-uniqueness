import TwoAxisHelicoid.PaperActualInfiniteSheetPath


noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- The signed choice of limiting normal is immaterial to the number of actual sheets. -/
def BlowdownRegularAtlas.HasUnboundedNormalFiber {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (z:E3):Prop:=
  ∃hz:z∈L \ S,UnboundedHeightMultiplicity (l:Filter ℕ)
    (fun j b=>z+b • euclideanUnitChartNormal (A.patches z hz).position 0∈range (fun p=>a j • coordinateToEuclidean (s.position p)))

theorem BlowdownRegularAtlas.unbounded_normal_fiber_continues_in_leaf_parameter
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
      ∀γ:C(unitInterval,ℂ),(∀t,γ t∈Ω) → A.HasUnboundedNormalFiber (F (γ 0)).position →
        ∀t,A.HasUnboundedNormalFiber (F (γ t)).position:=by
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
  have eq(t:unitInterval): A.HasUnboundedNormalFiber (F (γ t)).position ↔ UnboundedHeightMultiplicity (l:Filter ℕ) (fun j=>hit j t):=by
    let q:=F (γ t)
    have qr:=A.leaf_subset_regular reg q.mem_leaf
    let nv:=euclideanUnitChartNormal (A.patches q.position qr).position 0
    have sign:V (γ t)=nv ∨ V (γ t)= -nv:=A.cover_chart_normal_at_center reg F (γ t) (smooth _ (within t)) (geom _ (within t)).2
    have ix:X (γ t)=q.position:=surfaceEuclidean_toCartesian _
    have norm:=unbounded_normal_fiber_orientation_independent Z (l:Filter ℕ) q.position (V (γ t)) nv sign
    constructor
    · rintro ⟨_,hc⟩
      change UnboundedHeightMultiplicity _ (fun j b=>X (γ t)+b • V (γ t)∈range (Z j))
      rw [ix];exact norm.mpr hc
    · intro hc
      change UnboundedHeightMultiplicity _ (fun j b=>X (γ t)+b • V (γ t)∈range (Z j)) at hc
      rw [ix] at hc;exact ⟨qr,norm.mp hc⟩
  have move:=A.infinitely_many_original_sheets_continue_along_path hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op smooth geom γ within ((eq 0).mp many)
  exact fun t=>(eq t).mpr (unbounded_height_multiplicity_at_path_point hit move t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.unbounded_normal_fiber_continues_in_leaf_parameter
