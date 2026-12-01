import TwoAxisHelicoid.RegularSlabContactComponents
import TwoAxisHelicoid.CompactCatenoidSublevelComponent
import TwoAxisHelicoid.CatenoidSublevelInnerReach
import TwoAxisHelicoid.AccessibleComponentsPath
import TwoAxisHelicoid.CatenoidPreciseSublevelBound

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Laplacian

theorem separated_components_of_subset {E : Type*} [TopologicalSpace E]
    {S U : Set E} (contained : S⊆U) {a b : E} (bS : b∈S)
    (separate : connectedComponentIn U a≠connectedComponentIn U b) :
    connectedComponentIn S a≠connectedComponentIn S b := by
  intro equal
  have member : b∈connectedComponentIn S a := equal.symm ▸ mem_connectedComponentIn bS
  exact separate (connectedComponentIn_eq (connectedComponentIn_mono a contained member))

/-- A critical catenoid contact on an actual compact minimal disk
patch produces two points near the comparison center in distinct
components of a physical ball. They are joined by a path through the
contact point in a controlled larger ball. All compactness and
comparison inputs are derived inside this proof chain. -/
theorem minimal_catenoid_contact_inner_branches {M : Type*}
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
    let S := {q : Schoenflies.Plane | ‖coordinateToEuclidean (Y (χ q)-c)‖<B}
    ∃ a b : Schoenflies.Plane,
      ‖coordinateToEuclidean (Y (χ a)-c)‖<r ∧
      ‖coordinateToEuclidean (Y (χ b)-c)‖<r ∧
      connectedComponentIn S a≠connectedComponentIn S b ∧
      ∃ γ : Path a b, p∈range γ ∧
        ∀ t, ‖coordinateToEuclidean (Y (χ (γ t))-c)‖<5*B/4 := by
  let B := catenoidLeafScale (Y (χ p)-c)
  let U := {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B}
  let V := {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)≤B}
  obtain ⟨a,b,aU,bU,separate,_,_,accessA,accessB⟩ :=
    regular_minimal_slab_critical_contact_components continuousY regular minimal parameter
      positive thin above inside critical nontrivial
  have compact (q : Schoenflies.Plane) : IsCompact (closure (connectedComponentIn U q)) :=
    compact_catenoid_sublevel_component continuousY compactK parameter image positive above thin edge q
  obtain ⟨x,xA,xNear⟩ := minimal_plane_catenoid_component_reaches_inner
    continuousY regular minimal parameter positive above thin aU (compact a)
  obtain ⟨y,yB,yNear⟩ := minimal_plane_catenoid_component_reaches_inner
    continuousY regular minimal parameter positive above thin bU (compact b)
  have openU : IsOpen U := by
    have continuousL := continuous_truncated_catenoid_on_slab
      ((continuousY.comp parameter.continuous).sub continuous_const) positive thin
    have same : U={q : Schoenflies.Plane | truncatedCatenoidLevel r (Y (χ q)-c)<B} := by
      ext q
      exact (truncated_catenoid_sublevel above _).symm
    rw [same]
    exact isOpen_lt continuousL continuous_const
  have contained : U⊆V := fun q h =>
    (show catenoidLeafScale (Y (χ q)-c)<B from h).le
  obtain ⟨distinct,γ,path,through⟩ := path_through_accessible_components openU contained
    aU bU separate accessA accessB xA yB
  let S := {q : Schoenflies.Plane | ‖coordinateToEuclidean (Y (χ q)-c)‖<B}
  have smallSet : S⊆U := fun q hq => (catenoidLeafScale_le_physical_norm _).trans_lt hq
  have yS : y∈S := yNear.trans above
  refine ⟨x,y,xNear,yNear,separated_components_of_subset smallSet yS distinct,γ,through,?_⟩
  intro t
  exact thin_slab_catenoid_sublevel_precise_bound positive above (thin (γ t))
    (path (mem_range_self t))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_catenoid_contact_inner_branches
