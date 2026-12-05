import TwoAxisHelicoid.PaperActualSingleLeafTransportsAllIdealLabels
import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Manifold ContDiff
theorem one_regular_sheet_has_subsingleton_actual_material_fiber
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L){x:E3}(reg:x∈L \ P)(nz:x≠0)
    (regular:∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (single:¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L x):
    (materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x).Subsingleton:=by
  rintro u ⟨p,px,pu⟩ v ⟨q,qx,qv⟩
  have ov:=actual_connected_single_sheet_transports_all_material_ideal_limits s hs j jp normal hS d hd core rp target lim
    finer shr A (K:={x}) isPreconnected_singleton (by simpa using reg) (by simpa using nz)
    (by simpa using regular) hits outside (by simpa using single) (mem_singleton x) (mem_singleton x) px qx pu
  exact tendsto_nhds_unique ov qv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_regular_sheet_has_subsingleton_actual_material_fiber
