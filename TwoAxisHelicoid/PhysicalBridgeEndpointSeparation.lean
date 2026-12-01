import TwoAxisHelicoid.PhysicalBridgeHalfspaceSeparation

namespace TwoAxisHelicoid
open Complex Set Topology

/-- The fixed actual endpoints of a forward bridge cannot be joined
in the backward half-space. Keeping the endpoints fixed lets later
path extensions reuse the supplied forward bridge. -/
theorem physical_bridge_endpoints_cannot_join {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : ℂ → M} (parameter : IsOpenEmbedding χ)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈range χ, |Y q 2|≤r/200)
    {x y : M} (xIn : x∈range χ) (yIn : y∈range χ)
    (xNear : ‖coordinateToEuclidean (Y x)‖<r) (yNear : ‖coordinateToEuclidean (Y y)‖<r)
    (separate : connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} x≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} y)
    (bridge : JoinedIn {q | q∈range χ ∧
      (q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
        ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖<5*B/4)} x y) :
    ¬JoinedIn {q | q∈range χ ∧ Y q 0<4*r} x y := by
  obtain ⟨a,rfl⟩ := xIn
  obtain ⟨b,rfl⟩ := yIn
  intro backward
  have first := embedding_lifts_joinedIn parameter.isEmbedding bridge
  have second := embedding_lifts_joinedIn parameter.isEmbedding backward
  exact plane_minimal_bridge_halfspace_separation continuousY regular minimal parameter
    positive gap (fun z => thin (χ z) (mem_range_self z)) xNear yNear separate first second

/-- The fixed-endpoint statement for the actual Euclidean plane
parameter, transported through its standard complex homeomorphism. -/
theorem physical_plane_bridge_endpoints_cannot_join {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈range χ, |Y q 2|≤r/200)
    {x y : M} (xIn : x∈range χ) (yIn : y∈range χ)
    (xNear : ‖coordinateToEuclidean (Y x)‖<r) (yNear : ‖coordinateToEuclidean (Y y)‖<r)
    (separate : connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} x≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} y)
    (bridge : JoinedIn {q | q∈range χ ∧
      (q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
        ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖<5*B/4)} x y) :
    ¬JoinedIn {q | q∈range χ ∧ Y q 0<4*r} x y := by
  let e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let ψ : ℂ → M := χ ∘ e
  have parameterψ : IsOpenEmbedding ψ := parameter.comp e.isOpenEmbedding
  have rangeψ : range ψ=range χ := e.surjective.range_comp χ
  have thinψ : ∀ q∈range ψ, |Y q 2|≤r/200 := by rwa [rangeψ]
  have xψ : x∈range ψ := by rwa [rangeψ]
  have yψ : y∈range ψ := by rwa [rangeψ]
  have bridgeψ : JoinedIn {q | q∈range ψ ∧
      (q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
        ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖<5*B/4)} x y := by
    rwa [rangeψ]
  have result := physical_bridge_endpoints_cannot_join continuousY regular minimal parameterψ
    positive gap thinψ xψ yψ xNear yNear separate bridgeψ
  simpa only [rangeψ] using result

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_plane_bridge_endpoints_cannot_join
