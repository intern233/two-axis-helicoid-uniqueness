import TwoAxisHelicoid.PaperRawPolarSmallCurvatureMarks
import TwoAxisHelicoid.PaperRawSecondaryMarkedConeTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- Under the raw isolated-origin alternative, the entire actual positive
leaf, its normalized conjugate height, and its small second-jet polar
marks are constructed in a common physical coordinate system. -/
theorem raw_two_axis_isolated_blowdown_has_flat_high_flux_marks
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

    :∃(m:E3)(φ:E3→ℝ)(Z:ℂ→E3)(F:ℂ→ℂ)(b:ℝ),(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0 ∧
      Topology.IsEmbedding (fun q:complexUnitDisk=>Z (q:ℂ)) ∧ range (fun q:complexUnitDisk=>Z (q:ℂ))=A.leaf m ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧ (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧
        ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧ AnalyticOnNhd ℂ F complexUnitDisk ∧
      (∀z∈complexUnitDisk,(F z).re=inner ℝ (Z z) m ∧ (F z).im=φ (Z z)+b) ∧ ContinuousOn φ (A.leaf m) ∧
      (∀r:ℝ,0<r → φ (r • m)=0) ∧
      ∀δ:ℝ,0<δ → ∃κ:ℝ,0<κ ∧ κ<1 ∧ ∀r:ℝ,0<r → ∀M:ℝ,
        ∃p:cm1OpenDisk 1,0<‖Z p‖ ∧ ‖Z p‖<r ∧ κ*‖Z p‖ < inner ℝ (Z p) m ∧ M < |φ (Z p)| ∧
          ‖Z p‖*surfaceCurvatureScale (physicalDiskCartesian Z) p≤δ ∧
          ∀v:ℂ,|inner ℝ (fderiv ℝ Z p v) m|≤δ*‖fderiv ℝ Z p v‖:=by
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have normal:=raw_isolated_axes_normal_plane_choice s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth
  obtain ⟨m,axis,flat⟩:∃m:E3,(m=e1 ∨ m=e3) ∧ IsFlatBlowdownPlane A m 0:=
    normal.elim (fun h=>⟨e1,Or.inl rfl,h⟩) (fun h=>⟨e3,Or.inr rfl,h⟩)
  obtain ⟨φ,Z,F,b,emb,ran,geo,an,rep,ct,base,_⟩:=raw_normal_original_axis_global_axis_normalized_flux
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  refine ⟨m,φ,Z,F,b,axis,flat,emb,ran,geo,an,rep,ct,base,?_⟩
  exact raw_polar_marks_with_arbitrarily_small_scaled_curvature s horizontal vertical finer shrinks A iso blowup regular hits outside
    N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_two_axis_isolated_blowdown_has_flat_high_flux_marks
