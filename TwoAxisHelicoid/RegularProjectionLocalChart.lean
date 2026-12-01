import TwoAxisHelicoid.HeightProjectionLocalChart
import Mathlib.Topology.IsLocalHomeomorph

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Any nonsingular orthogonal projection of an actual regular surface
provides local coordinates. No quantitative slope or curvature bound is
needed for this inverse function theorem. -/
theorem regular_projection_local_chart {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart Y e) {q : M} (inside : q∈e.source)
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    (injective : Function.Injective
      ((normalReferencePlane V).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))))) :
    ∃ k : OpenPartialHomeomorph M (normalReferencePlane V), q∈k.source ∧
      ∀ w∈k.source, k w=(normalReferencePlane V).orthogonalProjectionOnto
        (coordinateToEuclidean (Y w)-c) := by
  let z := e q
  let P := (normalReferencePlane V).orthogonalProjectionOnto
  let D := coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) z)
  let A := P.comp D
  have dimension : Module.finrank ℝ ℂ=Module.finrank ℝ (normalReferencePlane V) :=
    Complex.finrank_real_complex.trans (normalReferencePlane_finrank unit).symm
  have surjective : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp injective
  let d := (LinearEquiv.ofBijective A.toLinearMap ⟨injective,surjective⟩).toContinuousLinearEquiv
  let Z := coordinateToEuclidean ∘ Y ∘ e.symm
  have data := regular z (e.map_source inside)
  have smoothZ : ContDiffAt ℝ ∞ Z z :=
    coordinateToEuclidean.contDiff.contDiffAt.comp _ data.1
  have derivativeZ : HasFDerivAt Z D z := coordinateToEuclidean.hasFDerivAt.comp z
    (data.1.differentiableAt (by simp)).hasFDerivAt
  let G := fun w : ℂ => P (Z w-c)
  have smoothG : ContDiffAt ℝ ∞ G z :=
    P.contDiff.contDiffAt.comp _ (smoothZ.sub contDiffAt_const)
  have derivativeG : HasFDerivAt G (d : ℂ →L[ℝ] normalReferencePlane V) z :=
    P.hasFDerivAt.comp z (derivativeZ.sub_const c)
  let h := smoothG.toOpenPartialHomeomorph G derivativeG (by simp)
  refine ⟨e.trans h,⟨inside,smoothG.mem_toOpenPartialHomeomorph_source derivativeG (by simp)⟩,?_⟩
  intro w hw
  change P (coordinateToEuclidean (Y (e.symm (e w)))-c)=_
  rw [e.left_inv hw.1]

/-- On any open region where the actual projected differential is
injective, the geometric projection is a local homeomorphism. -/
theorem regular_projection_isLocalHomeomorphOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1) {U : Set M}
    (injective : ∀ q∈U, Function.Injective
      ((normalReferencePlane V).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))))) :
    IsLocalHomeomorphOn (fun q => (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y q)-c)) U := by
  apply IsLocalHomeomorphOn.mk
  intro q hq
  obtain ⟨k,source,equal⟩ := regular_projection_local_chart (regular q)
    (mem_chart_source ℂ q) unit (injective q hq) (c:=c)
  exact ⟨k,source,fun w hw => (equal w hw).symm⟩

end TwoAxisHelicoid
