import TwoAxisHelicoid.PaperAngularOscillationOnBoundedSpeedPaths
import TwoAxisHelicoid.PaperRectifiableOriginalMaterialPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold ENNReal NNReal unitInterval
/-- On a compact regular blowdown region separated from zero, every
rectifiable material path of bounded normalized Euclidean length has uniformly
small full angular diameter. The length is the actual metric total variation,
and the parameter and material layer may change with the scale index. -/
theorem original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    {K:Set E3} (compact:IsCompact K) (off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (B:ℝ≥0) {ε:ℝ} (ep:0<ε):∀ᶠ i in l,
      let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀γ:C(unitInterval,s.carrier),eVariationOn (Z ∘ γ) univ≤(B:ℝ≥0∞) →
        (∀t,Z (γ t)∈K) → ∀t v,dist (d (j (γ t))) (d (j (γ v)))<ε:=by
  let X(i:ℕ)(p:s.carrier):=a i • coordinateToEuclidean (s.position p)
  let g:=d ∘ j
  obtain ⟨δ,dp,control⟩:=compact_regular_region_has_uniform_component_oscillation l X g compact (by
    intro x hx
    obtain ⟨w,wp,c⟩:=regular_blowdown_ball_components_retain_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr (off x hx) (regular x hx)
    exact ⟨w,wp,fun ε hp=>(c w wp le_rfl ε hp).mono (fun i h p near q hq=>(h p near q hq).2)⟩)
  filter_upwards [bounded_speed_paths_have_uniform_small_ideal_oscillation l X g dp control B (half_pos ep)] with i small
  intro Z γ length inK t v
  have emb:IsEmbedding (X i):=(Homeomorph.smulOfNeZero (a i) (pos i).ne').isEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  obtain ⟨f,_,range,lip⟩:=rectifiable_material_path_lipschitz_trace emb γ B length
  have fit(w:unitInterval):X i (f w)∈K:=by
    obtain ⟨z,e⟩:=range ▸ (show f w∈Set.range f from mem_range_self w)
    exact e ▸ inK z
  obtain ⟨z,zt⟩:=(show γ t∈Set.range f from range.symm ▸ mem_range_self t)
  obtain ⟨w,wv⟩:=(show γ v∈Set.range f from range.symm ▸ mem_range_self v)
  have ht:=small f lip fit z
  have hv:=small f lip fit w
  change dist (g (γ t)) (g (γ v))<ε
  rw [←zt,←wv]
  linarith [dist_triangle_right (g (f z)) (g (f w)) (g (f 0))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle
