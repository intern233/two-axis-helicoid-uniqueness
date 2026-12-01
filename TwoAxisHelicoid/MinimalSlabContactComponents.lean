import TwoAxisHelicoid.CatenoidContactComponentSeparation
import TwoAxisHelicoid.TruncatedCatenoidJordanMaximum
import TwoAxisHelicoid.PlaneParameterLocalCoordinates

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Laplacian

/-- On a plane-parametrized actual minimal patch, a nontrivial
critical catenoid contact in a thin slab has two distinct global
sublevel components whose closures both contain the contact point.
The global scalar, its continuity, and its boundary maximum property
are derived from the geometric data. -/
theorem minimal_slab_critical_contact_components {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (h : OpenPartialHomeomorph M ℂ) {p : Schoenflies.Plane}
    (source : χ p∈h.source) {c : Fin 3 → ℝ} {r : ℝ} (positive : 0<r)
    (thin : ∀ q, |(Y (χ q)-c) 2|≤r/100)
    (above : r<catenoidLeafScale (Y (χ p)-c))
    (inside : Y (χ p)-c∈CatenoidThinCone)
    (hx : ∀ᶠ w in 𝓝 (h (χ p)),
      (∀ j, HarmonicAt (fun u => (Y (h.symm u)-c) j) w) ∧
        ConformalCoordinateDerivatives (fun u => Y (h.symm u)-c) w)
    (injective : Function.Injective
      (fderiv ℝ (fun u => Y (h.symm u)-c) (h (χ p))))
    (critical : fderiv ℝ (fun u => catenoidLeafScale (Y (h.symm u)-c)) (h (χ p))=0)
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
  let B := catenoidLeafScale (Y (χ p)-c)
  let X := fun w => Y (h.symm w)-c
  let f := fun q : Schoenflies.Plane => truncatedCatenoidLevel r (Y (χ q)-c)-B
  have center : X (h (χ p))=Y (χ p)-c := by
    simp only [X,h.left_inv source]
  obtain ⟨e,es,ep,coordinates⟩ := plane_parameter_local_coordinates parameter h source
  obtain ⟨continuousF,maximum⟩ := minimal_slab_truncated_scalar_data continuousY regular minimal
    parameter positive above.le thin
  have cone : X (h (χ p))∈CatenoidThinCone := center.symm ▸ inside
  have continuousX : ContinuousAt X (h (χ p)) :=
    (analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)).continuousAt
  have actualTruncation := truncated_catenoid_level_germ continuousX cone
    (show r<catenoidLeafScale (X (h (χ p))) by rw [center]; exact above)
  have identity : ∀ᶠ w in 𝓝 (h (χ p)),
      f (e w)=catenoidLeafScale (X w)-catenoidLeafScale (X (h (χ p))) := by
    filter_upwards [coordinates,actualTruncation] with w coord actual
    change truncatedCatenoidLevel r (Y (χ (e w))-c)-B=_
    rw [coord,show Y (h.symm w)-c=X w from rfl,actual,center]
  have notConstant : ¬(fun w => catenoidLeafScale (X w)) =ᶠ[𝓝 (h (χ p))]
      fun _ => catenoidLeafScale (X (h (χ p))) := by
    intro constant
    apply nontrivial
    filter_upwards [(h.continuousAt source).eventually constant,h.open_source.mem_nhds source]
      with q equal qh
    simpa only [X,h.left_inv qh,h.left_inv source] using equal
  have result := catenoid_critical_contact_separates_global_sublevel continuousF maximum
    e es hx injective cone critical notConstant identity
  rw [ep] at result
  have sets : {q : Schoenflies.Plane | f q<0}=
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} := by
    ext q
    exact sub_neg.trans (truncated_catenoid_sublevel above _)
  rw [sets] at result
  have closedSets : {q : Schoenflies.Plane | f q≤0}=
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)≤B} := by
    ext q
    change max r (catenoidLeafScale (Y (χ q)-c))-B≤0 ↔ _
    rw [sub_nonpos,max_le_iff]
    exact and_iff_right above.le
  rw [closedSets] at result
  obtain ⟨a,b,negativeA,negativeB,separate,closeA,closeB,accessA,accessB⟩ := result
  refine ⟨a,b,?_,?_,separate,closeA,closeB,accessA,accessB⟩
  · exact (truncated_catenoid_sublevel above _).mp (sub_neg.mp negativeA)
  · exact (truncated_catenoid_sublevel above _).mp (sub_neg.mp negativeB)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_slab_critical_contact_components
