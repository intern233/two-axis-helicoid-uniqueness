import TwoAxisHelicoid.PaperFiniteRadialTiltConformalEnd
import TwoAxisHelicoid.PaperArbitrarySingleShellFiniteEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal

/-- On any blowdown of the original surface, a single regular compact annulus without
double sheets forces conformal compactification of the given induced complex structure. -/
theorem paper_construction_2_9_part_2_of_single_regular_blowdown_shell
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {t u:ℝ} (tp:0<t) (up:1<u) (reg:∀x:E3,t≤‖x‖→‖x‖≤u*t→x∉P)
    (single:∀x:E3,t≤‖x‖→‖x‖≤u*t→x∈L→¬HasDoubleNormalSheets s
      (N ∘ coordinateToEuclidean ∘ s.position) a l P L x):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  exact paper_construction_2_9_part_2_of_finite_original_radial_tilt s hs normal hS
    (arbitrary_single_regular_annulus_forces_finite_original_radial_energy finer shrinks A regular hits outside
      _ nc unit orth t u tp up reg single)

/-- On every shell of every honest blowdown of a noncompactifiable original conformal
end there is a singular point or a genuine pair of normal sheets. -/
theorem raw_every_blowdown_shell_singular_or_double_of_no_conformal_fill
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∀t u:ℝ,0<t→1<u→∃x:E3,t≤‖x‖ ∧ ‖x‖≤u*t ∧
      (x∈P ∨ (x∈L ∧ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L x)):=by
  intro t u tp up
  by_contra h
  apply no
  apply paper_construction_2_9_part_2_of_single_regular_blowdown_shell s hs normal hS finer shrinks A regular hits outside tp up
  · exact fun x lo hi hx=>h ⟨x,lo,hi,Or.inl hx⟩
  · exact fun x lo hi hx double=>h ⟨x,lo,hi,Or.inr ⟨hx,double⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_every_blowdown_shell_singular_or_double_of_no_conformal_fill
