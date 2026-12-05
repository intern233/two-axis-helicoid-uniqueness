import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperEveryOriginalSampleAtEveryPointOfANonzeroAxialSingularPlaneHasVanishingConjugateHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- With the actual singular axis filling every height, every original
material sequence with a finite spatial limit has vanishing rescaled
untranslated axial conjugate on its own atlas filter. -/
theorem every_original_axial_companion_sample_has_zero_blowdown_value_from_linear_growth
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))

    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {B:ℝ}(growth:∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖coordinateToEuclidean (s.position p)‖))
    {x:E3}(p:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x)):
    Tendsto (fun i=>inner ℝ m (a i • coordinateToEuclidean (Y (p i)))) (l:Filter ℕ) (𝓝 0):=by
  obtain ⟨full,_,_⟩:=linear_original_axial_companion_growth_forces_full_flat_raw_support s horizontal vertical finer shrinks A
    blowup regular hits outside hs normal hS no axis fp conf K Y R ck rc ru ro companion growth
  have unique(c:ℝ)(y:E3)(hy:y∈S)(yh:inner ℝ y m=c):y=c • m:=yh ▸ (conf y hy).1
  by_cases zero:inner ℝ x m=0
  · have org:=paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
    apply linear_original_axial_companion_growth_annihilates_every_central_plane_sample s finer (shrinks.mono_left finer) A
      regular hits outside ck Y R ru ro companion fp org _ growth zero p cv
    intro y hy yh
    simpa only [zero_smul] using unique 0 y hy yh
  · let c:=inner ℝ x m
    have mark:c • m∈S:=full ▸ mem_range_self c
    have level:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
    have flat:IsFlatBlowdownPlane A m c:=by simpa only [level] using (conf _ mark).2
    exact all_original_samples_of_an_entire_nonzero_axial_singular_plane_have_zero_limiting_companion_height s finer shrinks A
      regular hits outside ck Y R ru ro companion (hs.symm ▸ normal) horizontal vertical axis zero mark (blowup _ mark) flat (unique c) rfl p cv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_axial_companion_sample_has_zero_blowdown_value_from_linear_growth
