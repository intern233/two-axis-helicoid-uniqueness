import TwoAxisHelicoid.PaperSpinMorseBandInnerPatch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinMorseBlockWeight (a : ℝ) (z : ℂ) : ℝ := spinSaddleBump a z.re * spinSaddleBump a z.im

theorem spinMorseBlockWeight_smooth (a : ℝ) : ContDiff ℝ ∞ (spinMorseBlockWeight a) :=
  ((spinSaddleBump_smooth a).comp Complex.reCLM.contDiff).mul ((spinSaddleBump_smooth a).comp Complex.imCLM.contDiff)

theorem spinMorseBlockWeight_bounds (a : ℝ) (z : ℂ) : spinMorseBlockWeight a z∈Icc 0 1 := by
  obtain ⟨h1,h2⟩ := spinSaddleBump_bounds a z.re
  obtain ⟨h3,h4⟩ := spinSaddleBump_bounds a z.im
  exact ⟨mul_nonneg h1 h3,(mul_le_of_le_one_left h3 h2).trans h4⟩

theorem spinMorseBlockWeight_off {a : ℝ} (h : 0<a) (z : ℂ) (off : 2*a ≤ spinMorseCrossRadius z) :
    spinMorseBlockWeight a z=0 := by
  rcases le_max_iff.mp off with b|b
  · rw [spinMorseBlockWeight,spinSaddleBump_zero h b,zero_mul]
  · rw [spinMorseBlockWeight,spinSaddleBump_zero h b,mul_zero]

theorem spinMorseBlockWeight_one {a : ℝ} (h : 0<a) (z : ℂ) (inner : spinMorseCrossRadius z≤a) :
    spinMorseBlockWeight a z=1 := by
  rw [spinMorseBlockWeight,spinSaddleBump_plateau h (max_le_iff.mp inner).1,
    spinSaddleBump_plateau h (max_le_iff.mp inner).2,one_mul]

theorem spinMorseBlockWeight_extension [T2Space Y] (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {a R : ℝ}
    (disk : c.target=ball 0 R) (ap : 0<a) (small : 4*a<R) {p : Y} (hp : p∈c.source) (cz : c p=0) :
    ∃ w:Y→ℝ,ContMDiff Rp 𝓘(ℝ) ∞ w ∧ (∀ y,w y∈Icc 0 1) ∧ w=ᶠ[𝓝 p] 1 ∧
      (∀y∈c.source,w y=spinMorseBlockWeight a (c y)) ∧
      (∀y∉spinMorseClosedSquare c (2*a),w y=0) := by
  obtain ⟨w,sw,inside,out⟩ := spin_extend_coordinate_bump c (r:=4*a) (disk ▸ closedBall_subset_ball small)
    (spinMorseBlockWeight a) (spinMorseBlockWeight_smooth a)
    (fun z hz=>spinMorseBlockWeight_off ap z (by linarith [spinMorseNorm_le_twice_cross z]))
  refine ⟨w,sw,?_,?_,inside,?_⟩
  · intro y
    by_cases hy:y∈c.source
    · rw [inside _ hy]; exact spinMorseBlockWeight_bounds _ _
    · rw [(out _ hy).self_of_nhds]; exact ⟨le_rfl,zero_le_one⟩
  · have hc := spinMorseCrossRadius_continuous.continuousAt.comp (c.toOpenPartialHomeomorph.continuousAt hp)
    have hi : spinMorseCrossRadius (c p)<a := by rw [cz];simpa [spinMorseCrossRadius] using ap
    have near := hc (Iio_mem_nhds hi)
    filter_upwards [c.open_source.mem_nhds hp,near] with z zs hz
    exact (inside z zs).trans (spinMorseBlockWeight_one ap _ hz.le)
  · intro y hy
    by_cases ys : y∈c.source
    · have high : 2*a < spinMorseCrossRadius (c y) := by
        by_contra! h
        exact hy ((spinMorseClosedSquare_iff c disk (r:=2*a) (by linarith) y).mpr ⟨ys,h⟩)
      rw [inside y ys,spinMorseBlockWeight_off ap _ high.le]
    · exact (out _ ys).self_of_nhds

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseBlockWeight_extension
