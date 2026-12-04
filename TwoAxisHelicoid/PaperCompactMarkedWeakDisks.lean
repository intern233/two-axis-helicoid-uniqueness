import TwoAxisHelicoid.PaperFiniteMaterialDiskCover
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A single eventual set and seed tolerance supplies the original smooth
weak solutions through every sufficiently close marked material point on
every disk of a finite cover of an arbitrary compact test support. -/
theorem BlowdownRegularAtlas.compact_marked_original_weak_disks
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
      (∀ z∈Ω,(∀ j, HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ K:Set ℂ, IsCompact K → K⊆Ω →
      ∃ J:Finset K, ∃ r:K→ℝ, (∀ z, 0<r z) ∧ K ⊆ ⋃ i ∈ J, ball i.val (r i) ∧
        (∀ i ∈ J, closedBall i.val (2*r i) ⊆ Ω) ∧
        ∀ ε>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ j in (l:Filter ℕ), ∀ k:J,
          let W:=ball k.val.val (2*r k.val)
          ∀ b∈W, ∀ p:s.carrier, ∀ t:ℝ, |t|<δ →
          a j • coordinateToEuclidean (s.position p)=X b+t • V b →
          ∃ u:ℂ→ℝ, ∃ f:ℂ→s.carrier, u b=t ∧ f b=p ∧
            ContDiffOn ℝ ∞ u W ∧ ContinuousOn f W ∧ PhysicalSheetWeakAreaEquation Y u W ∧
            ∀ w∈W, |u w|+‖fderiv ℝ u w‖<ε ∧
              a j • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom K kc sub
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  let P (W:Set ℂ) (ε:ℝ) (j:ℕ) (δ:ℝ) : Prop := ∀ b∈W, ∀ p:s.carrier, ∀ t:ℝ, |t|<δ →
          a j • coordinateToEuclidean (s.position p)=X b+t • V b →
          ∃ u:ℂ→ℝ, ∃ f:ℂ→s.carrier, u b=t ∧ f b=p ∧
            ContDiffOn ℝ ∞ u W ∧ ContinuousOn f W ∧ PhysicalSheetWeakAreaEquation Y u W ∧
            ∀ w∈W, |u w|+‖fderiv ℝ u w‖<ε ∧
              a j • coordinateToEuclidean (s.position (f w))=X w+u w • V w
  let Q (W:Set ℂ) : Prop := ∀ ε>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ j in (l:Filter ℕ), P W ε j δ
  have localQ : ∀ z ∈ Ω, ∃ U : Set ℂ, IsOpen U ∧ z∈U ∧ U⊆Ω ∧
      ∀ W:Set ℂ, IsOpen W → IsCompact (closure W) → closure W⊆U → Q W :=
    A.marked_original_weak_area_windows hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf geom
  obtain ⟨J,r,pos,covers,windows⟩ := finite_material_disk_cover kc sub Q localQ
  refine ⟨J,r,pos,covers,fun i hi => (windows i hi).1,?_⟩
  intro ε ep
  let W (i:J) := ball i.val.val (2*r i.val)
  exact finite_material_chart_threshold (fun (i:J) j d => P (W i) ε j d)
    (fun _ _ _ _ he raw b hb p t ht => raw b hb p t (ht.trans_le he))
    (fun k => (windows k.val k.property).2 ε ep)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.compact_marked_original_weak_disks
