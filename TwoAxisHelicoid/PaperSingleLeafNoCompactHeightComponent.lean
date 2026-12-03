import TwoAxisHelicoid.PaperRawBlowdownHeightComponentUnbounded
import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A compact off-origin part of a single regular leaf cannot consist
of a whole relatively open piece of one height level if it contains a
transverse point. Only relative level isolation on that leaf is required;
isolation from other leaves follows from genuine multiplicity one. -/
theorem raw_single_sheet_leaf_has_no_compact_isolated_transverse_level
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (closedL:IsClosed L)
    (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    {K:Set E3} (compact:IsCompact K) (regK:K⊆L \ S) (away:(0:E3)∉K)
    (single:∀ y∈K,¬HasDoubleNormalSheets s N a l S L y)
    {x:E3} (xk:x∈K) (Q:ActualRegularLimitPatch s a l L x) (F:HelicoidSpatialFrame)
    (transverse:fderiv ℝ (blowdownFrameLinearHeight F ∘ coordinateToEuclidean ∘ Q.position) 0≠0)
    (onlyLeaf:∀ y∈K,∃ U∈𝓝 y,∀ z∈U,z∈A.leaf y → blowdownFrameLinearHeight F z=blowdownFrameLinearHeight F x → z∈K) : False := by
  let H:=blowdownFrameLinearHeight F
  let T:=L∩H ⁻¹' {H x}
  obtain ⟨p,px,escape⟩:=raw_transverse_blowdown_height_component_reaches_origin_or_infinity finer A.positive shrinks closedL outside Q F transverse
  let W:Set T:=Subtype.val ⁻¹' K
  have op:IsOpen W:=by
    apply isOpen_iff_mem_nhds.mpr
    intro y yk
    obtain ⟨U,uy,inside⟩:=onlyLeaf y yk
    obtain ⟨P,d,ρ,_,_,rp,cover,belongs,_⟩:=raw_no_double_sheets_isolates_one_compact_regular_plaque finer A (regK yk) (regular y (regK yk).2) hits outside N continuous unit orth (single y yk)
    have near:(Subtype.val: T→E3) ⁻¹' (U∩ball (y:E3) ρ)∈𝓝 y:=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem uy (ball_mem_nhds _ rp))
    apply mem_of_superset near
    intro z hz
    exact inside z hz.1 (belongs (cover ⟨z.property.1,hz.2⟩)) z.property.2
  have cl:IsClopen W:=⟨compact.isClosed.preimage continuous_subtype_val,op⟩
  have pw:p∈W:=by change (p:E3)∈K;rwa [px]
  have sub:=cl.connectedComponent_subset pw
  rcases escape with ⟨q,hq,eq⟩|unbounded
  · exact away (eq ▸ (show (q:E3)∈K from sub hq))
  · obtain ⟨z,_,bound⟩:=compact.exists_isMaxOn ⟨x,xk⟩ continuous_norm.continuousOn
    obtain ⟨q,hq,too⟩:=unbounded ‖z‖
    exact (not_lt_of_ge (show ‖(q:E3)‖≤‖z‖ from bound (sub hq))) too
end
end TwoAxisHelicoid.Paper
