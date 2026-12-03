import TwoAxisHelicoid.PaperCenteredBlowdownNormalTilt

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff

/-- At all directions in the compact angular set only the tangent plane and
regularity of the limiting physical surface are required. -/
def HasRegularHorizontalBlowdownsOn (s : PaperSurface) (K : Set E3) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0<a n) → Tendsto a atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (S L : Set E3) (l : Ultrafilter ℕ) (A : BlowdownRegularAtlas s (a ∘ φ) l S L),
      StrictMono φ ∧ (l:Filter ℕ)≤atTop ∧
      (∀ x∉S, ∃ U∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q)∈U →
        surfaceCurvatureScale (fun z => a (φ n) • s.position z) q≤B) ∧
      (∀ x∉L, ∃ U∈𝓝 x, ∀ᶠ n in atTop,∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q)∉U) ∧
      ∀ x∈L, x∈K → x∉S ∧
        (![1,0,0] : Fin 3 → ℝ)∈A.tangentPlane x ∧ (![0,1,0] : Fin 3 → ℝ)∈A.tangentPlane x

/-- Tilt decays uniformly in any closed range of directions with
regular horizontal blowdowns. Taking a fixed compact range away from
the two poles yields a fixed spatial cone with arbitrary small slope. -/
theorem uniform_normal_tilt_on_compact_directions (s : PaperSurface)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    {K : Set E3} (compact : IsCompact K) (planes : HasRegularHorizontalBlowdownsOn s K)
    (ε : ℝ) (ep : 0<ε) :
    ∃ R : ℝ, ∀ p : s.carrier,
      let X := coordinateToEuclidean (s.position p)
      R≤‖X‖ → ‖X‖⁻¹ • X∈K → Real.sqrt (1-(N X 2)^2)<ε := by
  let X := coordinateToEuclidean ∘ s.position
  change ∃ R : ℝ, ∀ p : s.carrier, R≤‖X p‖ → ‖X p‖⁻¹ • X p∈K → Real.sqrt (1-(N (X p) 2)^2)<ε
  by_contra! no
  choose p far direction bad using fun n : ℕ => no ((n:ℝ)+1)
  let a := fun n => ‖X (p n)‖⁻¹
  have pos (n : ℕ) : 0<‖X (p n)‖ := lt_of_lt_of_le (by positivity) (far n)
  have ap (n : ℕ) : 0<a n := inv_pos.mpr (pos n)
  have shrink : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n => (by linarith : (n:ℝ)≤(n:ℝ)+1).trans (far n)) tendsto_natCast_atTop_atTop)
  let f := fun n => a n • X (p n)
  obtain ⟨v,hv,φ,mono,lim⟩ := compact.tendsto_subseq (show ∀ n,f n∈K from direction)
  obtain ⟨ψ,S,L,l,A,mono₂,refineL,regular,outside,horiz⟩ := planes (a ∘ φ) (fun n => ap (φ n)) (shrink.comp mono.tendsto_atTop)
  let z := fun n => p (φ (ψ n))
  have cv : Tendsto (fun n => (a ∘ φ ∘ ψ) n • coordinateToEuclidean (s.position (z n))) atTop (𝓝 v) :=
    lim.comp mono₂.tendsto_atTop
  have vl : v∈L := by
    by_contra miss
    obtain ⟨U,uv,absent⟩ := outside v miss
    obtain ⟨n,arrives,missing⟩ := ((cv.eventually uv).and absent).exists
    exact missing (z n) arrives
  obtain ⟨ns,hx,hy⟩ := horiz v vl hv
  have tilt := actual_normal_tilt_at_regular_horizontal_blowdown s normal refineL A z cv ⟨vl,ns⟩
    (regular _ ns) outside hx hy
  obtain ⟨n,low⟩ := (tilt.eventually_lt_const ep).exists
  exact (bad (φ (ψ n))).not_gt low

end TwoAxisHelicoid.Paper
