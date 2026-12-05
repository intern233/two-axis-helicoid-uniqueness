import TwoAxisHelicoid.PaperAnActualOriginalCompactAxialSingularIntervalBlowsUpToTheEntireAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- The same diagonal scale detects unbounded original curvature at every
real axial height, on all sufficiently late surfaces and after every
further selection. -/
theorem every_true_axial_height_has_diverging_curvature_on_the_growing_original_windows
    (s:PaperSurface)(m:E3){b:ℕ→ℝ}{d:ℝ}(dp:0<d)
    (samples:∀n:ℕ,∀t:ℝ,|t|≤((n:ℝ)+1)*d→
      ∃p:s.carrier,dist (b n • coordinateToEuclidean (s.position p)) (t • m)<1/((n:ℝ)+1) ∧
        (n:ℝ)+1<surfaceCurvatureScale (fun q=>b n • s.position q) p):
    ∀t:ℝ,∀V∈𝓝 (t • m),∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,b i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>b i • s.position q) p:=by
  intro t V vn B
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp vn
  have D:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (fun n=>by linarith :∀n:ℕ,(n:ℝ)≤(n:ℝ)+1) tendsto_natCast_atTop_atTop
  filter_upwards [D.eventually_ge_atTop (|t|/d),D.eventually_ge_atTop B,tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ep] with n hi low tiny
  obtain ⟨p,near,big⟩:=samples n t ((div_le_iff₀ dp).mp hi)
  exact ⟨p,sub (mem_ball.mpr (near.trans tiny)),low.trans_lt big⟩

/-- True curvature divergence on every point of this line forces every
further actual atlas to register the entire line in its singular set. -/
theorem all_further_original_blowdowns_detect_a_given_line_of_curvature
    (s:PaperSurface)(m:E3){b:ℕ→ℝ}
    (sing:∀t:ℝ,∀V∈𝓝 (t • m),∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,b i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>b i • s.position q) p)
    (φ:ℕ→ℕ)(ph:Tendsto φ atTop atTop){S:Set E3}
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,(b ∘ φ) i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>(b ∘ φ) i • s.position q) p≤B):
    ∀t:ℝ,t • m∈S:=by
  intro t
  by_contra missing
  obtain ⟨V,nb,K,small⟩:=regular _ missing
  obtain ⟨i,low,⟨p,atV,high⟩⟩:=(small.and (ph.eventually (sing t V nb K))).exists
  exact high.not_ge (low p atV)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_axial_height_has_diverging_curvature_on_the_growing_original_windows
#print axioms TwoAxisHelicoid.Paper.all_further_original_blowdowns_detect_a_given_line_of_curvature

