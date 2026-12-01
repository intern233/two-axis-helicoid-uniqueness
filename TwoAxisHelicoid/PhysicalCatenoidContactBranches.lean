import TwoAxisHelicoid.CatenoidContactInnerBranches
import TwoAxisHelicoid.EmbeddedComponentCorrespondence

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Laplacian

/-- The two branches and the controlled connecting path live on the
original manifold. A connection outside the chosen plane parameter
cannot merge them, because the actual ball misses the patch boundary. -/
theorem minimal_catenoid_contact_physical_branches {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K) {p : Schoenflies.Plane} {c : Fin 3 → ℝ} {r : ℝ}
    (positive : 0<r) (thin : ∀ q, |(Y (χ q)-c) 2|≤r/100)
    (above : r<catenoidLeafScale (Y (χ p)-c))
    (inside : Y (χ p)-c∈CatenoidThinCone)
    (edge : ∀ q∈frontier K,
      4*catenoidLeafScale (Y (χ p)-c)<‖coordinateToEuclidean (Y q-c)‖)
    (critical : fderiv ℝ (fun u => catenoidLeafScale
      (Y ((chartAt ℂ (χ p)).symm u)-c)) ((chartAt ℂ (χ p)) (χ p))=0)
    (nontrivial : ¬∀ᶠ q in 𝓝 (χ p),
      catenoidLeafScale (Y q-c)=catenoidLeafScale (Y (χ p)-c)) :
    let B := catenoidLeafScale (Y (χ p)-c)
    let S := {q : M | ‖coordinateToEuclidean (Y q-c)‖<B}
    ∃ a b : M, a∈interior K ∧ b∈interior K ∧
      ‖coordinateToEuclidean (Y a-c)‖<r ∧ ‖coordinateToEuclidean (Y b-c)‖<r ∧
      connectedComponentIn S a≠connectedComponentIn S b ∧
      ∃ γ : Path a b, χ p∈range γ ∧
        ∀ t, γ t∈interior K ∧ ‖coordinateToEuclidean (Y (γ t)-c)‖<5*B/4 := by
  let B := catenoidLeafScale (Y (χ p)-c)
  let S := {q : M | ‖coordinateToEuclidean (Y q-c)‖<B}
  obtain ⟨a,b,closeA,closeB,separate,γ,through,bound⟩ :=
    minimal_catenoid_contact_inner_branches continuousY regular minimal compactK parameter image
      positive thin above inside edge critical nontrivial
  have inPatch (q : Schoenflies.Plane) : χ q∈interior K := image ▸ mem_range_self q
  have avoids : Disjoint S (frontier K) := by
    apply Set.disjoint_left.mpr
    intro q qS boundary
    have far := edge q boundary
    change ‖coordinateToEuclidean (Y q-c)‖<B at qS
    have bp : 0<B := positive.trans above
    linarith
  have different := compact_patch_component_separation parameter compactK image avoids
    (closeA.trans above) (closeB.trans above) separate
  refine ⟨χ a,χ b,inPatch a,inPatch b,closeA,closeB,different,
    γ.map parameter.continuous,?_,?_⟩
  · obtain ⟨t,equal⟩ := through
    exact ⟨t,congrArg χ equal⟩
  · intro t
    exact ⟨inPatch (γ t),bound t⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_catenoid_contact_physical_branches
