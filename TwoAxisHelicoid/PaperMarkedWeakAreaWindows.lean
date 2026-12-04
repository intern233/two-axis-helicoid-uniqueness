import TwoAxisHelicoid.PaperMarkedNormalChartWindows
import TwoAxisHelicoid.PaperActualWeakMinimalGraphPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The sheet through each prescribed original seed satisfies the actual
weak first variation for the physical area density throughout the window.
The witnesses retain the original material point and the signed height. -/
theorem BlowdownRegularAtlas.marked_original_weak_area_windows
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
      ∀ z∈Ω, ∃ U:Set ℂ, IsOpen U ∧ z∈U ∧ U⊆Ω ∧
        ∀ W:Set ℂ, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∀ ε>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ i in (l:Filter ℕ),
        ∀ b∈W, ∀ p:s.carrier, ∀ t:ℝ, |t|<δ →
          a i • coordinateToEuclidean (s.position p)=X b+t • V b →
          ∃ u:ℂ→ℝ, ∃ f:ℂ→s.carrier, u b=t ∧ f b=p ∧
            ContDiffOn ℝ ∞ u W ∧ ContinuousOn f W ∧ PhysicalSheetWeakAreaEquation Y u W ∧
            ∀ w∈W, |u w|+‖fderiv ℝ u w‖<ε ∧
              a i • coordinateToEuclidean (s.position (f w))=X w+u w • V w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom z hz
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  have smooth (w:ℂ) (hw:w∈Ω):AnalyticAt ℝ Y w :=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom w hw).1 j)
  obtain ⟨U,ou,zu,uΩ,chart⟩ := A.marked_original_smooth_chart_windows
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf
    (fun w hw=>⟨(smooth w hw).contDiffAt,(geom w hw).2.2⟩) z hz
  refine ⟨U,ou,zu,uΩ,?_⟩
  intro W ow kc sub ε ep
  have inside:closure W⊆Ω:=sub.trans uΩ
  obtain ⟨κ,kp,gram⟩:=compact_normal_graph_positive_gram op kc inside geom
  obtain ⟨d,dp,windows⟩:=chart W ow kc sub (min κ ε) (lt_min kp ep)
  refine ⟨d,dp,?_⟩
  filter_upwards [windows] with i raw
  intro b hb p t ht atSeed
  obtain ⟨u,f,atHeight,atPoint,su,cf,info⟩:=raw b hb p t ht atSeed
  have positive (w:ℂ) (hw:w∈W):0<coordinateGram (fun z=>Y z+u z • harmonicChartNormal Y z) w:=
    gram w (subset_closure hw) u ((su.contDiffAt (ow.mem_nhds hw)).differentiableAt (by simp))
      ((info w hw).1.trans_le (min_le_left _ _))
  refine ⟨u,f,atHeight,atPoint,su,cf,?_,?_⟩
  · exact physical_original_sheet_weak_area (A.positive i) ow (fun w hw=>geom w (inside (subset_closure hw)))
      su cf (fun w hw=>(info w hw).2) positive
  · exact fun w hw=>⟨(info w hw).1.trans_le (min_le_right _ _),(info w hw).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.marked_original_weak_area_windows
