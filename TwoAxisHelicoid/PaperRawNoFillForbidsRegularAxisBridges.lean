import TwoAxisHelicoid.PaperDistinctPhysicalAxisRayAngleGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff ENNReal NNReal unitInterval

/-- Failure to fill the original induced structure forces every bounded-speed
bridge between two distinct signed axial tails out of every compact regular
region of each shrinking physical surface. The length here is total variation
in the actual normalized Euclidean metric. -/
theorem raw_no_fill_forbids_bounded_bridges_between_distinct_axis_rays
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (ax:x1Axis⊆M)(az:x3Axis⊆M)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ}{l:Filter ℕ}(pos:∀i,0<a i)(shr:Tendsto a l (𝓝 0))
    {K:Set E3}(compact:IsCompact K)(off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (k m:Fin 4)(diff:k≠m)(B:ℝ≥0):
    ∃T:ℝ,∀ᶠ i in l,let Z:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
      ∀γ:C(unitInterval,s.carrier),eVariationOn (Z ∘ γ) univ≤(B:ℝ≥0∞) → (∀t,Z (γ t)∈K) →
      ∀b≥T,∀c≥T,coordinateToEuclidean (s.position (γ 0))=physicalAxisRay k b →
      coordinateToEuclidean (s.position (γ 1))≠physicalAxisRay m c:=by
  let _:=S
  have emb:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  have hm:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  obtain ⟨d,r,R,rp,rr,atlas,core,target,atR,escape⟩:=raw_nonfillable_surface_has_finite_modulus_collar hm hS no
  obtain ⟨ε,ep,T,separate⟩:=distinct_physical_axis_rays_separate_in_round_end hm normal hS ax az
    d rp rr atlas core target atR escape k m diff
  refine ⟨T,?_⟩
  filter_upwards [original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s hs j jp normal hS
    d atlas core rp target atR pos shr compact off regular B ep] with i small
  intro Z γ length inK b hb c hc at0 at1
  exact (separate b hb c hc _ _ ((jp _).trans at0) ((jp _).trans at1)).not_gt
    (small γ length inK 0 1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_forbids_bounded_bridges_between_distinct_axis_rays
