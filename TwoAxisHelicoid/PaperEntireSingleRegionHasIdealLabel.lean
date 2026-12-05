import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
import TwoAxisHelicoid.PaperActualSingleLeafTransportsAllIdealLabels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff
/-- Every nonempty connected single-sheet regular region carries one
actual ideal-circle label for all original samples along the same ultrafilter. -/
theorem actual_connected_single_sheet_has_common_round_ideal_label
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L){K:Set E3}(connected:IsPreconnected K)
    (reg:K⊆L \ P)(off:∀x∈K,x≠0)
    (regular:∀x∈K,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (single:∀x∈K,¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L x)
    (inh:K.Nonempty):∃u:RoundEndIdealCircle r,∀y∈K,∀q:ℕ→s.carrier,
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 y) →
      Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (u:ℂ)):=by
  obtain ⟨x,hx⟩:=inh
  let Q:=A.patches x (reg hx)
  let p:=fun i=>Q.parameter i 0
  have px:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x):=by
    have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
    rw [←Q.center]
    convert coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at z0) using 1
    funext i;exact (map_smul coordinateToEuclidean (a i) (s.position (p i))).symm
  let γ:=fun i=>j (p i)
  have hitt:Tendsto (fun i=>a i • (γ i:E3)) (l:Filter ℕ) (𝓝 x):=by simpa only [γ,jp] using px
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact A.positive shr (off x hx) hitt
  obtain ⟨u,read⟩:=escaping_material_ultrafilter_has_round_ideal_label d lim l γ far
  exact ⟨u,fun _y hy _q qy=>actual_connected_single_sheet_transports_all_material_ideal_limits s hs j jp normal hS
    d hd core rp target lim finer shr A connected reg off regular hits outside single hx hy px qy read⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_connected_single_sheet_has_common_round_ideal_label
