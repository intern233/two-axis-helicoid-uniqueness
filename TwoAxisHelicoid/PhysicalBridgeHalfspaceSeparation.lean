import TwoAxisHelicoid.PlaneBridgeHalfspaceSeparation

namespace TwoAxisHelicoid
open Complex Set Metric Topology

/-- An actual joining path contained in the image of an embedding
lifts to that embedding's domain. -/
theorem embedding_lifts_joinedIn {E M : Type*}
    [TopologicalSpace E] [TopologicalSpace M] {χ : E → M}
    (embedding : IsEmbedding χ) {U : Set M} {a b : E}
    (joined : JoinedIn (range χ∩U) (χ a) (χ b)) :
    JoinedIn (χ ⁻¹' U) a b := by
  have image : χ '' (χ ⁻¹' U)=range χ∩U := image_preimage_eq_inter_range.trans (inter_comm _ _)
  have aU : a∈χ ⁻¹' U := joined.source_mem.2
  have bU : b∈χ ⁻¹' U := joined.target_mem.2
  apply (embedding.isInducing.joinedIn_image aU bU).mp
  rwa [image]

/-- The two-center branch data on the actual parametrized disk
produce endpoints that cannot be joined in its backward half-space.
Both paths are genuine paths on the original surface carrier. -/
theorem physical_bridge_halfspace_separation {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : ℂ → M} (parameter : IsOpenEmbedding χ)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈range χ, |Y q 2|≤r/200)
    (branches : PhysicalBranchConnection Y (range χ) r B 0 (horizontalBridgeCenter B)) :
    ∃ x y : M, x∈range χ ∧ y∈range χ ∧
      ‖coordinateToEuclidean (Y x)‖<r ∧ ‖coordinateToEuclidean (Y y)‖<r ∧
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} x≠
        connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} y ∧
      ¬JoinedIn {q | q∈range χ ∧ Y q 0<4*r} x y := by
  obtain ⟨x,y,xin,yin,xnear,ynear,separate,joining⟩ := branches
  obtain ⟨a,rfl⟩ := xin
  obtain ⟨b,rfl⟩ := yin
  simp only [sub_zero] at xnear ynear separate
  refine ⟨χ a,χ b,mem_range_self a,mem_range_self b,xnear,ynear,separate,?_⟩
  intro backward
  have forwardLift := embedding_lifts_joinedIn parameter.isEmbedding joining
  have backwardLift := embedding_lifts_joinedIn parameter.isEmbedding backward
  exact plane_minimal_bridge_halfspace_separation continuousY regular minimal parameter
    positive gap (fun z => thin (χ z) (mem_range_self z)) xnear ynear separate
    forwardLift backwardLift

/-- The established global plane parameter can use the actual
Euclidean two-dimensional plane. Its conversion to complex
coordinates is the fixed orthonormal-basis homeomorphism. -/
theorem physical_plane_bridge_halfspace_separation {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈range χ, |Y q 2|≤r/200)
    (branches : PhysicalBranchConnection Y (range χ) r B 0 (horizontalBridgeCenter B)) :
    ∃ x y : M, x∈range χ ∧ y∈range χ ∧
      ‖coordinateToEuclidean (Y x)‖<r ∧ ‖coordinateToEuclidean (Y y)‖<r ∧
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} x≠
        connectedComponentIn {q | ‖coordinateToEuclidean (Y q)‖<B} y ∧
      ¬JoinedIn {q | q∈range χ ∧ Y q 0<4*r} x y := by
  let e : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let ψ : ℂ → M := χ ∘ e
  have openψ : IsOpenEmbedding ψ := parameter.comp e.isOpenEmbedding
  have rangeψ : range ψ=range χ := e.surjective.range_comp χ
  have slab : ∀ q∈range ψ, |Y q 2|≤r/200 := rangeψ.symm ▸ thin
  have data : PhysicalBranchConnection Y (range ψ) r B 0 (horizontalBridgeCenter B) :=
    rangeψ.symm ▸ branches
  have result := physical_bridge_halfspace_separation continuousY regular minimal openψ
    positive gap slab data
  simpa only [rangeψ] using result

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_plane_bridge_halfspace_separation
