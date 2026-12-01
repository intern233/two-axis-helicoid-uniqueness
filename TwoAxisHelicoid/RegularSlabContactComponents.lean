import TwoAxisHelicoid.MinimalSlabContactComponents
import TwoAxisHelicoid.RegularCatenoidCriticalCoordinates

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Laplacian

/-- The actual sublevel separation for a regular minimal surface in
its given smooth atlas. Conformal coordinates and harmonicity are
constructed from minimality rather than supplied as additional input. -/
theorem regular_minimal_slab_critical_contact_components {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {p : Schoenflies.Plane} {c : Fin 3 → ℝ} {r : ℝ} (positive : 0<r)
    (thin : ∀ q, |(Y (χ q)-c) 2|≤r/100)
    (above : r<catenoidLeafScale (Y (χ p)-c))
    (inside : Y (χ p)-c∈CatenoidThinCone)
    (critical : fderiv ℝ (fun u => catenoidLeafScale
      (Y ((chartAt ℂ (χ p)).symm u)-c)) ((chartAt ℂ (χ p)) (χ p))=0)
    (nontrivial : ¬∀ᶠ q in 𝓝 (χ p),
      catenoidLeafScale (Y q-c)=catenoidLeafScale (Y (χ p)-c)) :
    let U := {q : Schoenflies.Plane |
      catenoidLeafScale (Y (χ q)-c)<catenoidLeafScale (Y (χ p)-c)}
    ∃ a b : Schoenflies.Plane, a∈U ∧ b∈U ∧
      connectedComponentIn U a≠connectedComponentIn U b ∧
      p∈closure (connectedComponentIn U a) ∧
      p∈closure (connectedComponentIn U b) ∧
      JoinedIn {q | catenoidLeafScale (Y (χ q)-c)≤catenoidLeafScale (Y (χ p)-c)} p a ∧
      JoinedIn {q | catenoidLeafScale (Y (χ q)-c)≤catenoidLeafScale (Y (χ p)-c)} p b := by
  let d := chartAt ℂ (χ p)
  let z := d (χ p)
  let X := fun w => Y (d.symm w)-c
  have source : χ p∈d.source := mem_chart_source ℂ (χ p)
  have target : z∈d.target := d.map_source source
  have data := regular (χ p) z target
  have smooth : ContDiffAt ℝ 2 X z :=
    (data.1.of_le (by norm_num)).sub contDiffAt_const
  have derivative := (data.1.differentiableAt (by simp)).hasFDerivAt.sub_const c
  have injective : Function.Injective (fderiv ℝ X z) := by
    change Function.Injective (fderiv ℝ (fun x => (Y ∘ d.symm) x-c) z)
    rw [derivative.fderiv]
    exact data.2
  have zero : ∀ᶠ w in 𝓝 z, coordinateMeanCurvature X w=0 := by
    filter_upwards [d.open_target.mem_nhds target] with w hw
    have equation := minimal_surface_chart_meanCurvature_zero regular minimal (regular (χ p)) hw
    simpa only [one_smul,X,d,Function.comp_apply] using
      coordinate_minimal_dilation_translation (a:=1) one_ne_zero c equation
  have cone : X z∈CatenoidThinCone := by
    simpa only [X,z,d.left_inv source] using inside
  obtain ⟨k,ks,conformal,immersion,contact⟩ :=
    regular_catenoid_critical_conformal_coordinates smooth injective zero cone critical
  let h := d.trans k
  have hs : χ p∈h.source := ⟨source,ks⟩
  exact minimal_slab_critical_contact_components continuousY regular minimal parameter h hs
    positive thin above inside conformal immersion contact nontrivial

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regular_minimal_slab_critical_contact_components
