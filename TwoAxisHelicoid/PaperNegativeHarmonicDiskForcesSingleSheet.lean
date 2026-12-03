import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf
import TwoAxisHelicoid.PaperExactOrderedAreaComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Two actual original sheets at one point of the limiting leaf imply the full coefficient-one Jacobi inequality on every compactly supported test in every harmonic disk parametrizing the leaf. No Morse index, ambient curvature estimate on a cover, or base-leaf stability is supplied to the theorem. -/
theorem BlowdownRegularAtlas.physical_double_leaf_stable_on_harmonic_disk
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω →
      ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 r →
        0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom r rp R big within φ sφ cφ sub
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  have root:HasDoubleNormalSheets s N a l S L x:=(A.double_sheet_equiv_throughout_actual_leaf hN_cont hN_unit hN_perp hfiner regular hits outside p.mem_leaf).mpr double
  have atCenter:HasDoubleNormalSheets s N a l S L (F 0).position:=(A.double_sheet_equiv_throughout_actual_leaf hN_cont hN_unit hN_perp hfiner regular hits outside (F 0).mem_leaf).mp root
  have small:ball (0:ℂ) r⊆Ω:=ball_subset_closedBall.trans ((closedBall_subset_closedBall big.le).trans within)
  apply exact_ordered_physical_area_jacobi_comparison Y r rp (fun z hz=>geom z (small hz)) _ φ sφ cφ sub
  intro ε ep
  obtain ⟨_,u,v,su,sv,wu,wv,jets,_⟩:=(A.double_sheet_gives_two_weak_minimal_graphs hN_cont hN_unit hN_perp
    hfiner regular hits outside reg F Ω op sf geom atCenter r rp R big within ε ep).exists
  exact ⟨u,v,su,sv,wu,wv,jets⟩

/-- A negative Jacobi test on any relatively compact disk of a genuine conformal leaf parameter forces multiplicity one everywhere on that leaf in the original approximating sequence. No assumption on its global fundamental group is used. -/
theorem BlowdownRegularAtlas.negative_harmonic_disk_forces_single_sheet_leaf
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
      (∀ z∈Ω,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω →
      (∃ φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆ball 0 r ∧
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0) →
      ∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom r rp R big within negative y hy double
  obtain ⟨φ,sφ,cφ,sub,neg⟩:=negative
  exact neg.not_ge (A.physical_double_leaf_stable_on_harmonic_disk hN_cont hN_unit hN_perp hfiner regular hits outside reg
    ⟨y,hy⟩ double F Ω op sf geom r rp R big within φ sφ cφ sub)

end TwoAxisHelicoid.Paper
