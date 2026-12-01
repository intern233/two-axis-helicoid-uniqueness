import TwoAxisHelicoid.HeightControlledSectionSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- The actual projection of a regular surface is a local chart when
the directional height differential is small. The chart is constructed
by the inverse function theorem, not assumed as a graphical hypothesis. -/
theorem height_controlled_projection_local_chart {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart Y e) {q : M} (inside : q∈e.source)
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    (height : ∀ v : ℂ, |⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ e.symm) (e q) v),V⟫|≤
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) v)‖/2) :
    ∃ k : OpenPartialHomeomorph M (normalReferencePlane V), q∈k.source ∧
      ∀ w∈k.source, k w=(normalReferencePlane V).orthogonalProjectionOnto
        (coordinateToEuclidean (Y w)-c) := by
  let z := e q
  let P := (normalReferencePlane V).orthogonalProjectionOnto
  let D := coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) z)
  let Z := coordinateToEuclidean ∘ Y ∘ e.symm
  have reg := regular z (e.map_source inside)
  have smoothZ : ContDiffAt ℝ ∞ Z z :=
    coordinateToEuclidean.contDiff.contDiffAt.comp _ reg.1
  have derivativeZ : HasFDerivAt Z D z := coordinateToEuclidean.hasFDerivAt.comp z
    (reg.1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d, identifies, _⟩ := height_controlled_projected_differential_isomorphism
    (D:=D) (surfaceCartesianEquiv.symm.injective.comp reg.2) unit height
  let G := fun w : ℂ => P (Z w-c)
  have smoothG : ContDiffAt ℝ ∞ G z :=
    P.contDiff.contDiffAt.comp _ (smoothZ.sub contDiffAt_const)
  have derivativeG : HasFDerivAt G (d : ℂ →L[ℝ] normalReferencePlane V) z := by
    rw [identifies]
    exact P.hasFDerivAt.comp z (derivativeZ.sub_const c)
  let h := smoothG.toOpenPartialHomeomorph G derivativeG (by simp)
  refine ⟨e.trans h, ⟨inside,smoothG.mem_toOpenPartialHomeomorph_source derivativeG (by simp)⟩, ?_⟩
  intro w hw
  change P (coordinateToEuclidean (Y (e.symm (e w)))-c)=_
  rw [e.left_inv hw.1]

/-- A continuous right inverse of a local homeomorphism has open image
near each point. This excludes other points of a connected component
from entering through the interior of the constructed section. -/
theorem local_projection_section_image_mem_nhds {M E : Type*}
    [TopologicalSpace M] [TopologicalSpace E] {f : E → M} {g : M → E}
    {U : Set E} (openU : IsOpen U) {u : E} (hu : u∈U)
    (continuous : ContinuousAt f u) (right : ∀ v∈U, g (f v)=v)
    (k : OpenPartialHomeomorph M E) (inside : f u∈k.source)
    (agrees : ∀ w∈k.source, k w=g w) : f '' U∈𝓝 (f u) := by
  have small : {v | v∈U ∧ f v∈k.source}∈𝓝 u :=
    inter_mem (openU.mem_nhds hu) (continuous.eventually (k.open_source.mem_nhds inside))
  obtain ⟨W, subset, openW, uw⟩ := mem_nhds_iff.mp small
  have ku : k (f u)=u := (agrees _ inside).trans (right u hu)
  have present : f u∈k.symm '' (k.target∩W) := by
    refine ⟨u, ⟨?_,uw⟩, ?_⟩
    · rw [←ku]
      exact k.map_source inside
    · exact (congrArg k.symm ku.symm).trans (k.left_inv inside)
  apply mem_of_superset ((k.symm.isOpen_image_source_inter openW).mem_nhds present)
  rintro w ⟨v,hv,rfl⟩
  have data := subset hv.2
  refine ⟨v,data.1,?_⟩
  have kv : k (f v)=v := (agrees _ data.2).trans (right v data.1)
  exact (k.left_inv data.2).symm.trans (congrArg k.symm kv)

/-- Every open part of a height-controlled continuous projection section
is open in the original surface itself. -/
theorem height_controlled_surface_section_open_image {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {f : normalReferencePlane V → M} {U : Set (normalReferencePlane V)}
    (openU : IsOpen U) (continuous : ContinuousOn f U)
    (right : ∀ u∈U, (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f u))-c)=u)
    (height : ∀ u∈U, ∀ v : ℂ, |⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ (f u)).symm) ((chartAt ℂ (f u)) (f u)) v),V⟫|≤
      ‖coordinateToEuclidean
        (fderiv ℝ (Y ∘ (chartAt ℂ (f u)).symm) ((chartAt ℂ (f u)) (f u)) v)‖/2) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨k,inside,agrees⟩ := height_controlled_projection_local_chart
    (regular (f u)) (mem_chart_source ℂ _) unit (height u hu) (c:=c)
  exact local_projection_section_image_mem_nhds openU hu
    (continuous.continuousAt (openU.mem_nhds hu)) right k inside agrees

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.height_controlled_projection_local_chart
#print axioms TwoAxisHelicoid.local_projection_section_image_mem_nhds
#print axioms TwoAxisHelicoid.height_controlled_surface_section_open_image
