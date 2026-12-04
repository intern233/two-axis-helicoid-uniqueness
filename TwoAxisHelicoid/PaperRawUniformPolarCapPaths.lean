import TwoAxisHelicoid.PaperRawNormalizedCapPathSequence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

/-- On every positive angular cap there is a scale-independent
Lipschitz bound for a genuine path on the normalized leaf joining
each marked point to the positive normal axis. -/
theorem raw_original_axis_uniform_physical_polar_cap_paths
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)
    {C R₀:ℝ}(cp:0<C)(quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {η:ℝ}(ep:0<η):
    ∃K:ℝ≥0,∀(R:ℝ)(y:E3),0<R→‖y‖=1→η ≤ inner ℝ y m→R • y∈L→
      ∃γ:unitInterval→E3,LipschitzWith K γ ∧ γ 0=y ∧ γ 1=m ∧ ∀t,R • γ t∈A.leaf m:=by
  classical
  by_contra bad
  have pick(n:ℕ):∃(R:ℝ)(y:E3),0<R ∧ ‖y‖=1 ∧ η ≤ inner ℝ y m ∧ R • y∈L ∧
      ¬∃γ:unitInterval→E3,LipschitzWith (n:ℝ≥0) γ ∧ γ 0=y ∧ γ 1=m ∧ ∀t,R • γ t∈A.leaf m:=by
    by_contra! no
    apply bad
    refine ⟨(n:ℝ≥0),?_⟩
    intro R y rp norm ht im
    exact no R y rp norm ht im
  choose R y rp norm height leaf fail using pick
  obtain ⟨v,_,φ,mono,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (fun n=>show y n∈sphere (0:E3) 1 from by simpa only [mem_sphere,dist_zero_right] using norm n)
  have h:η ≤ inner ℝ v m:=ge_of_tendsto (cv.inner tendsto_const_nhds) (.of_forall fun n=>height (φ n))
  obtain ⟨i,γ,lip,a,b,inside⟩:=raw_original_axis_normalized_cap_path_sequence s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat cp quad
    (R ∘ φ) (fun n=>rp _) (y ∘ φ) (fun n=>leaf _) cv (ep.trans_le h)
  exact fail (φ i) ⟨γ,lip.weaken (by exact_mod_cast (show i≤φ i from mono.le_apply)),a,b,inside⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_original_axis_uniform_physical_polar_cap_paths
