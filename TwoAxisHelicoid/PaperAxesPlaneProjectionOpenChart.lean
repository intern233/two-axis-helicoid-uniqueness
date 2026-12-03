import TwoAxisHelicoid.PaperFiniteProjectionTurns
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.RegularGraphCoordinates
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Projection onto the plane containing the two original axes is locally one-to-one at every point of the
physical surface where the prescribed normal has nonzero component perpendicular to the two given axes. -/
theorem raw_axes_plane_projection_open_local_chart {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    IsLocalHomeomorphOn (fun x : M => spatialGraphProjection 0 2 (WithLp.ofLp (x:E3))) {q | N q 1 ≠ 0} := by
  apply IsLocalHomeomorphOn.mk
  intro q nz
  let _ := S
  let _ := hS.1
  let e := chartAt ℂ q
  let p := e q
  let F := fun x : M => WithLp.ofLp (x:E3)
  let P := spatialGraphProjection 0 2
  let Y := F ∘ e.symm
  let D := fderiv ℝ Y p
  have mem : q ∈ e.source := mem_chart_source ℂ _
  have target := e.map_source mem
  have r := (paper_induced_atlas_harmonic hM hS normal.continuous normal.unit e (chart_mem_atlas ℂ q)).1 p target
  have dy : HasFDerivAt Y D p := (r.1.differentiableAt (by simp)).hasFDerivAt
  have eu : HasFDerivAt (fun w => (e.symm w : E3)) (coordinateToEuclidean.comp D) p :=
    coordinateToEuclidean.hasFDerivAt.comp p dy
  have ort (w : ℂ) : ⟪coordinateToEuclidean (D w),N q⟫ = 0 := by
    have o := normal.perpendicular _ p _ eu (.of_forall fun z => (e.symm z).property) w
    simpa only [ContinuousLinearMap.comp_apply,p,e.left_inv mem] using o
  have kernel {w : ℂ} (zw : P (D w) = 0) : w = 0 := by
    have a : D w 0 = 0 := congrArg Complex.re zw
    have b : D w 2 = 0 := congrArg Complex.im zw
    have h := ort w
    have eq : N q 1 * D w 1 = 0 := by
      simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply] at h
      change D w 0 * N q 0 + D w 1 * N q 1 + D w 2 * N q 2 = 0 at h
      rw [a,b,zero_mul,zero_mul,zero_add,add_zero] at h
      exact (mul_comm _ _).trans h
    have c := (mul_eq_zero.mp eq).resolve_left nz
    apply r.2
    change D w = D 0
    rw [map_zero]
    funext i
    fin_cases i <;> assumption
  let g := fun w => P (Y w)
  have dg : HasFDerivAt g (P.comp D) p := P.hasFDerivAt.comp p dy
  have one : Injective (P.comp D) := by
    intro x y eq
    apply sub_eq_zero.mp
    apply kernel
    simpa [map_sub] using sub_eq_zero.mpr eq
  have bij : Bijective (P.comp D) := ⟨one,LinearMap.injective_iff_surjective.mp one⟩
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (P.comp D).toLinearMap bij).toContinuousLinearEquiv
  have sg : ContDiffAt ℝ ∞ g p := P.contDiff.contDiffAt.comp p r.1
  have strict : HasStrictFDerivAt g (L : ℂ →L[ℝ] ℂ) p :=
    sg.hasStrictFDerivAt' dg (by simp)
  let H := strict.toOpenPartialHomeomorph g
  have inside : p ∈ H.source := strict.mem_toOpenPartialHomeomorph_source
  let T:=e.trans H
  refine ⟨T,⟨mem,inside⟩,?_⟩
  intro x hx
  change P (F x)=P (F (e.symm (e x)))
  rw [e.left_inv hx.1]
end TwoAxisHelicoid.Paper
