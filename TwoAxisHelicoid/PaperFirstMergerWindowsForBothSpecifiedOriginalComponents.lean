import TwoAxisHelicoid.PaperSmallOpenMaterialWindowsWithShortPhysicalArcs
import TwoAxisHelicoid.PaperFiniteOpenWindowsForceASimultaneousTwoComponentContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology NNReal

/-- Two distinct components with specified material basepoints in a common
open domain, joined through a small physical window. The domain contains the
entire lower ball, and both components are confined to the upper ball. -/
structure FirstMergerTwoArmWindow {S:Type*}[TopologicalSpace S](p q:S)(Y:S→E3)(b t:ℝ)(ε:ℝ≥0) where
  domain:Set S
  openDomain:IsOpen domain
  includes:Y ⁻¹' ball 0 b⊆domain
  confined:domain⊆Y ⁻¹' ball 0 t
  separate:q∉connectedComponentIn domain p
  window:Set S
  openWindow:IsOpen window
  windowConfined:window⊆Y ⁻¹' ball 0 t
  left:S
  right:S
  edge:S
  leftSide:left∈connectedComponentIn domain p∩window
  rightSide:right∈connectedComponentIn domain q∩window
  edgeBand:edge∈window ∧ b≤‖Y edge‖
  short:∀u∈window,∀v∈window,∃γ:unitInterval→S,Continuous γ ∧ γ 0=u ∧ γ 1=v ∧
    (∀t,γ t∈window) ∧ LipschitzWith ε (Y ∘ γ)

/-- At the exact first reconnection, both specified original endpoints,
including the designated escaping seed, genuinely feed the same small window.
Each whole incoming branch remains separate under all lower-ball connections. -/
theorem PhysicalFirstMergerSequence.two_specified_arms_reach_one_arbitrarily_small_window
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a)(i:ℕ)
    {b t:ℝ}(below:b≤1)(above:1<t)(ε:ℝ≥0)(ep:0<ε):
    let Y:=fun q:s.carrier=>a i • coordinateToEuclidean (s.position q)
    ‖Y core‖<b→‖Y (D.point i)‖<b→Nonempty (FirstMergerTwoArmWindow core (D.point i) Y b t ε):=by
  intro Y pBound qBound
  let _ : LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  let U:=Y ⁻¹' ball 0 b
  let V:=Y ⁻¹' ball 0 t
  have ct:Continuous Y:=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have uo:IsOpen U:=isOpen_ball.preimage ct
  have vo:IsOpen V:=isOpen_ball.preimage ct
  have uv:U⊆V:=preimage_mono (ball_subset_ball (below.trans above.le))
  have pu:core∈U:=mem_ball_zero_iff.mpr pBound
  have qu:D.point i∈U:=mem_ball_zero_iff.mpr qBound
  have separated:D.point i∉connectedComponentIn U core:=fun h=>below.not_gt ((D.exactOpen i b).mp h)
  have join:D.point i∈connectedComponentIn V core:=(D.exactOpen i t).mpr above
  have pc:=vo.connectedComponentIn.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr (uv pu))
  obtain ⟨γ,stay⟩:=pc.joinedIn core (mem_connectedComponentIn (uv pu)) (D.point i) join
  have joined:JoinedIn V core (D.point i):=⟨γ,fun t=>connectedComponentIn_subset V core (stay t)⟩
  let P:=fun W:Set s.carrier=>∀p∈W,∀q∈W,∃γ:unitInterval→s.carrier, Continuous γ ∧ γ 0=p ∧ γ 1=q ∧
    (∀t,γ t∈W) ∧ LipschitzWith ε (Y ∘ γ)
  have base:∀z∈V,∃W:Set s.carrier,IsOpen W ∧ z∈W ∧ W⊆V ∧ P W:=
    fun z zv=>small_open_material_windows_with_uniformly_short_physical_arcs s (a i) z (vo.mem_nhds zv) ε ep
  obtain ⟨H,W,ho,inc,sub,wo,ws,short,diff,⟨l,lh⟩,⟨r,rh⟩,e,ew,en⟩:=
    a_true_upper_path_has_one_window_touching_both_enlarged_lower_components uo uv pu qu separated joined base
  exact ⟨⟨H,ho,inc,sub,diff,W,wo,ws,l,r,e,lh,rh,⟨ew,le_of_not_gt (fun h=>en (mem_ball_zero_iff.mpr h))⟩,short⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.two_specified_arms_reach_one_arbitrarily_small_window
