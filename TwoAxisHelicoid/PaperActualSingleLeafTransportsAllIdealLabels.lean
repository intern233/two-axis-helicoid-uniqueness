import TwoAxisHelicoid.PaperConnectedLimitTransportsMaterialLabel
import TwoAxisHelicoid.PaperSingleSheetConnectedBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff

/-- On a connected regular multiplicity-one region, every sequence of
physical material points approaching any of its centers has the same ideal
label once a label is specified at a single center. -/
theorem actual_connected_single_sheet_transports_all_material_ideal_limits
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
    {x y:E3}(hx:x∈K)(hy:y∈K){p q:ℕ→s.carrier}
    (px:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 x))
    (qy:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 y))
    {u:ℂ}(u0:Tendsto (fun i=>d (j (p i))) (l:Filter ℕ) (𝓝 u)):
    Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 u):=by
  let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have samples(x:K):∃ p:ℕ→s.carrier,Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 (x:E3)):=by
    let Q:=A.patches x (reg x.property)
    let p:=fun i=>Q.parameter i 0
    have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
    refine ⟨p,?_⟩
    rw [←Q.center]
    convert coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at z0) using 1
    funext i;exact (map_smul coordinateToEuclidean (a i) (s.position (p i))).symm
  apply locally_collapsing_material_labels_propagate_on_connected_set (l:Filter ℕ) Z (d ∘ j)
    connected samples _ hx hy px qy u0
  intro v hv
  obtain ⟨U,uv,B,elem⟩:=regular v hv
  obtain ⟨t,tp,control⟩:=regular_blowdown_ball_components_retain_ideal_angle s hs j jp normal hS
    d hd core rp target lim A.positive shr (off v hv) ⟨U,uv,B,finer elem⟩
  obtain ⟨δ,dp,coherent⟩:=blowdown_single_sheet_all_nearby_points_preconnected_in_given_ball finer A
    (reg hv) (regular v hv) hits outside _ nc unit orth (single v hv) (by positivity:0<2*t)
  refine ⟨min t δ,lt_min tp dp,?_⟩
  intro ε ep
  filter_upwards [control t tp le_rfl ε ep,coherent] with i along conn
  intro p q hp hq
  obtain ⟨W,wc,wIn,wOut⟩:=conn
  have hpW:=wIn p (hp.trans_le (min_le_right _ _))
  have hqW:=wIn q (hq.trans_le (min_le_right _ _))
  have sub:W⊆Z i ⁻¹' ball v (2*t):=fun w hw=>wOut w hw
  exact (along q (hq.trans_le (min_le_left _ _)) p (wc.subset_connectedComponentIn hqW sub hpW)).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_connected_single_sheet_transports_all_material_ideal_limits
