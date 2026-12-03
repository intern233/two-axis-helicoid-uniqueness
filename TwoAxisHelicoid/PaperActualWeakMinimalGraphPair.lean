import TwoAxisHelicoid.PaperActualSmallSmoothDiskGraphs
import TwoAxisHelicoid.PaperCompactNormalGraphGram
import TwoAxisHelicoid.PaperOriginalSheetWeakEquation

noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Two ordered sheets of the original embedded minimal surface give two weak equations for the same geometric area density in the same fixed limiting chart, with arbitrarily small first jets. -/
theorem BlowdownRegularAtlas.double_sheet_gives_two_weak_minimal_graphs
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
      HasDoubleNormalSheets s N a l S L (F 0).position →
      ∀ r>0,∀ R>r,closedBall (0:ℂ) R⊆Ω → ∀ ε>0,∀ᶠ i in (l:Filter ℕ),
      ∃ u v:ℂ→ℝ,ContDiffOn ℝ ∞ u (ball 0 r) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        PhysicalSheetWeakAreaEquation Y u (ball 0 r) ∧ PhysicalSheetWeakAreaEquation Y v (ball 0 r) ∧
        (∀ w∈ball (0:ℂ) r,u w<v w ∧ |u w|+‖fderiv ℝ u w‖<ε ∧ |v w|+‖fderiv ℝ v w‖<ε) ∧
        ∃ f g:ℂ→s.carrier,ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧ ∀ w∈ball (0:ℂ) r,
          a i • coordinateToEuclidean (s.position (f w))=coordinateToEuclidean (Y w)+u w • euclideanUnitChartNormal Y w ∧
          a i • coordinateToEuclidean (s.position (g w))=coordinateToEuclidean (Y w)+v w • euclideanUnitChartNormal Y w := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom double r rp R big sub ε ep
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  have small:closedBall (0:ℂ) r⊆Ω:=(closedBall_subset_closedBall big.le).trans sub
  have inside:ball (0:ℂ) r⊆Ω:=ball_subset_closedBall.trans small
  have ax (w:ℂ) (hw:w∈Ω):AnalyticAt ℝ Y w:=
    analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((geom w hw).1 j)
  obtain ⟨δ,dp,gram⟩:=compact_normal_graph_positive_gram op (isCompact_closedBall _ _) small geom
  let η:=min δ ε
  have ep':0<η:=lt_min dp ep
  filter_upwards [A.double_sheet_produces_small_smooth_disk_graphs hN_cont hN_unit hN_perp hfiner regular hits outside
    reg F Ω op sf (fun w hw=>⟨(ax w hw).contDiffAt,(geom w hw).2.2⟩) double r rp R big sub η ep'] with i graphs
  obtain ⟨u,v,f,g,su,sv,cf,cg,data⟩:=graphs
  have ua (w:ℂ) (hw:w∈ball 0 r):|u w|+‖fderiv ℝ u w‖<η:=(data w hw).2.1
  have va (w:ℂ) (hw:w∈ball 0 r):|v w|+‖fderiv ℝ v w‖<η:=(data w hw).2.2.1
  have m1 (w:ℂ) (hw:w∈ball 0 r):a i • coordinateToEuclidean (s.position (f w))=
      coordinateToEuclidean (Y w)+u w • euclideanUnitChartNormal Y w:=(data w hw).2.2.2.1
  have m2 (w:ℂ) (hw:w∈ball 0 r):a i • coordinateToEuclidean (s.position (g w))=
      coordinateToEuclidean (Y w)+v w • euclideanUnitChartNormal Y w:=(data w hw).2.2.2.2
  have positive (h:ℂ→ℝ) (sh:ContDiffOn ℝ ∞ h (ball 0 r)) (bound:∀ w∈ball 0 r,|h w|+‖fderiv ℝ h w‖<η)
      (w:ℂ) (hw:w∈ball 0 r):0<coordinateGram (fun z=>Y z+h z • harmonicChartNormal Y z) w:=
    gram w (ball_subset_closedBall hw) h ((sh.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
      ((bound w hw).trans_le (min_le_left _ _))
  have localGeom:=fun z (hz:z∈ball (0:ℂ) r)=>geom z (inside hz)
  refine ⟨u,v,su,sv,physical_original_sheet_weak_area (A.positive i) isOpen_ball localGeom su cf m1 (positive u su ua),
    physical_original_sheet_weak_area (A.positive i) isOpen_ball localGeom sv cg m2 (positive v sv va),?_,?_⟩
  · exact fun w hw=>⟨(data w hw).1,(ua w hw).trans_le (min_le_right _ _),(va w hw).trans_le (min_le_right _ _)⟩
  · exact ⟨f,g,cf,cg,fun w hw=>⟨m1 w hw,m2 w hw⟩⟩

end TwoAxisHelicoid.Paper
