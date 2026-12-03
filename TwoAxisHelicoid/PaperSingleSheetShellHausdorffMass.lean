import TwoAxisHelicoid.PaperRawSingleSheetActualTangentCoverage
import Mathlib.MeasureTheory.Measure.Hausdorff
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace MeasureTheory
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal NNReal MeasureTheory
noncomputable section

/-- A common tail and a common finite mass bound on an entire compact
set follow from local mass bounds. Applies to possibly nonmeasurable
pieces, measured by their outer measure. -/
theorem compact_uniform_spatial_mass_on_filter {E ι:Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ:Measure E) (V:ι→Set E) {l:Filter ι} {K:Set E} (compact:IsCompact K)
    (localMass:∀ x∈K,∃ U∈𝓝 x,∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,μ (U∩V j)≤b):
    ∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,μ (K∩V j)≤b:=by
  apply compact.induction_on (p:=fun H=>∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,μ (H∩V j)≤b)
  · exact ⟨0,by simp,.of_forall (fun _=>by simp)⟩
  · intro U W inc h
    obtain ⟨b,bt,tail⟩:=h
    exact ⟨b,bt,tail.mono (fun j hj=>(measure_mono (inter_subset_inter_left _ inc)).trans hj)⟩
  · intro U W u w
    obtain ⟨b,bt,hb⟩:=u
    obtain ⟨c,ct,hc⟩:=w
    refine ⟨b+c,ENNReal.add_lt_top.mpr ⟨bt,ct⟩,?_⟩
    filter_upwards [hb,hc] with j jb jc
    rw [union_inter_distrib_right]
    exact (measure_union_le _ _).trans (add_le_add jb jc)
  · intro x hx
    obtain ⟨U,near,tail⟩:=localMass x hx
    exact ⟨U,mem_nhdsWithin_of_mem_nhds near,tail⟩

/-- In a compact shell all of whose regular limit points are single
sheets, the complete true rescaled spatial images have uniformly
bounded two-dimensional Hausdorff measure along the common filter. -/
theorem raw_single_sheet_compact_shell_uniform_hausdorff_area
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    {K:Set E3} (compact:IsCompact K) (reg:∀ x∈K,x∉S)
    (single:∀ x∈K, x∈L→¬HasDoubleNormalSheets s N a l S L x):
    ∃ b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in (l:Filter ℕ),μH[2] (K∩range (fun q=>a j • coordinateToEuclidean (s.position q)))≤b:=by
  apply compact_uniform_spatial_mass_on_filter _ _ compact
  intro x hx
  by_cases inside:x∈L
  · obtain ⟨r,B,D,rp,_,room,graph⟩:=raw_no_double_sheets_eventually_one_actual_tangent_graph finer A ⟨inside,reg x hx⟩
      (regular x (reg x hx)) (hits x inside) N continuous unit orth (single x hx inside)
    let U:=ball (0:ℂ) (5*r)
    let b:ℝ≥0∞:=(2:ℝ≥0∞)^(2:ℝ)*μH[2] (closedBall (0:ℂ) (5*r))
    have hf:μH[2] (closedBall (0:ℂ) (5*r))<⊤:=by
      have h:μH[(Module.finrank ℝ ℂ:ℝ)] (closedBall (0:ℂ) (5*r))<⊤:=(isCompact_closedBall (0:ℂ) (5*r)).measure_lt_top
      simpa using h
    have bt:b<⊤:=ENNReal.mul_lt_top (by norm_num) hf
    refine ⟨ball x r,ball_mem_nhds x rp,b,bt,?_⟩
    filter_upwards [graph] with j g
    obtain ⟨p,_,G,cover⟩:=g
    let F:=G.complexPosition (unit p)
    have lip:LipschitzOnWith 2 F U:=by
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa only [dist_eq_norm,NNReal.coe_ofNat] using G.complexPosition_variation (unit p) (ball_subset_ball room.le hw) (ball_subset_ball room.le hz)
    have inc:ball x r ∩ range (fun q=>a j • coordinateToEuclidean (s.position q))⊆F '' U:=by
      rintro y ⟨hy,q,rfl⟩
      obtain ⟨z,hz,eq⟩:=cover q (mem_ball.mp hy)
      refine ⟨z,hz,?_⟩
      change coordinateToEuclidean (a j • s.position (G.complexParameter (unit p) z))=_
      rw [map_smul,eq]
    exact (measure_mono inc).trans ((lip.hausdorffMeasure_image_le (d:=2) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (measure_mono (ball_subset_closedBall : U⊆closedBall (0:ℂ) (5*r))) (by positivity)))
  · obtain ⟨U,near,miss⟩:=outside x inside
    refine ⟨U,near,0,by simp,?_⟩
    filter_upwards [finer miss] with j none
    have eq:U∩range (fun q=>a j • coordinateToEuclidean (s.position q))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨yu,q,rfl⟩
      exact none q yu
    change μH[2] (U∩range (fun q=>a j • coordinateToEuclidean (s.position q)))≤0
    rw [eq,measure_empty]
end
end TwoAxisHelicoid.Paper
