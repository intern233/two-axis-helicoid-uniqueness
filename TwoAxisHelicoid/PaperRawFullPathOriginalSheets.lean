import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs
import TwoAxisHelicoid.PaperFullPathHeightContinuation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- Every prescribed path in a regular leaf parameter domain admits actual
small original sheet lifts from every sufficiently close material seed.
The path may make arbitrary turns and need not be null homotopic. -/
theorem BlowdownRegularAtlas.original_sheets_continue_along_any_path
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
      ∀ γ:C(unitInterval,ℂ), (∀ t,γ t∈Ω) → ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ j in (l:Filter ℕ),
        let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
        ∀ b:ℝ,|b|<δ → X (γ 0)+b • V (γ 0)∈range Z →
          ∃ g:C(unitInterval,ℝ),g 0=b ∧ ∀ t, |g t|<ε ∧ X (γ t)+g t • V (γ t)∈range Z := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom γ within
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let T:=fun (i:ℕ) (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let hit (i:ℕ) (t:unitInterval) (b:ℝ):Prop:=X (γ t)+b • V (γ t)∈range (T i)
  apply compact_path_height_continuation hit
  intro t
  obtain ⟨U,ou,mem,_,win⟩:=A.original_normal_seed_windows_in_leaf_parameter
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf
    (fun z hz=>⟨(geom z hz).1.of_le (by simp), (geom z hz).2⟩) (γ t) (within t)
  refine ⟨γ ⁻¹' U,ou.preimage γ.continuous,mem,?_⟩
  intro K compact sub ε ep
  obtain ⟨δ,dp,ev⟩:=win (γ '' K) (compact.image γ.continuous) (image_subset_iff.mpr sub) ε ep
  refine ⟨δ,dp,ev.mono ?_⟩
  intro i hi v inside b small hp
  obtain ⟨p,eq⟩:=hp
  obtain ⟨g,f,cg,_,g0,_,data⟩:=hi (γ v) (mem_image_of_mem γ inside) p b small eq
  exact ⟨g ∘ γ,cg.comp γ.continuous.continuousOn (fun _ hw=>mem_image_of_mem γ hw),g0,
    fun w hw=>⟨(data _ (mem_image_of_mem γ hw)).1,⟨f _,(data _ (mem_image_of_mem γ hw)).2⟩⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_sheets_continue_along_any_path
