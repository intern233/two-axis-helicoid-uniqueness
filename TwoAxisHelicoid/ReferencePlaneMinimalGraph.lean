import TwoAxisHelicoid.UniformTangentGraphTilt
import TwoAxisHelicoid.MinimalSurfaceGraphChart
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.GraphMeanCurvature
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import TwoAxisHelicoid.MinimalCurvatureProjectionSection

/-!
# Graphs over a reference plane are classical minimal graphs

For a unit vector `V`, the orthonormal frame `(e₁, e₂, V)` with
`e₁ + i e₂ = normalReferencePlaneCoordinates` (`referencePlaneFrame`) gives an
orthogonal change of coordinates of `ℝ³` (`referencePlaneFrameMap`). If a
smooth parametrization `f` of an embedded minimal surface projects to the
reference plane as `P_V (Y (f w) - x) = coords w`, then its height
`u w = ⟨Y (f w) - x, V⟩` satisfies `MinimalGraphEquation` and is smooth
(`referencePlane_minimal_graph`): in the frame coordinates the surface is
`euclideanGraph u`, and zero mean curvature is invariant under orthogonal
affine maps (`coordinate_minimal_orthogonal_affine`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

variable {V : SurfaceEuclideanSpace}

/-- The frame vectors `(coords 1, coords i, V)`. -/
def referencePlaneFrameVectors (unit : ‖V‖ = 1) : Fin 3 → SurfaceEuclideanSpace :=
  ![(normalReferencePlaneCoordinates unit 1 : SurfaceEuclideanSpace),
    (normalReferencePlaneCoordinates unit I : SurfaceEuclideanSpace), V]

theorem referencePlane_coords_inner (unit : ‖V‖ = 1) (a b : ℂ) :
    ⟪(normalReferencePlaneCoordinates unit a : SurfaceEuclideanSpace),
      (normalReferencePlaneCoordinates unit b : SurfaceEuclideanSpace)⟫ = ⟪a, b⟫ := by
  rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]

theorem referencePlane_coords_normal (unit : ‖V‖ = 1) (a : ℂ) :
    ⟪(normalReferencePlaneCoordinates unit a : SurfaceEuclideanSpace), V⟫ = 0 :=
  (normalReferencePlane_mem V _).mp (normalReferencePlaneCoordinates unit a).property

theorem referencePlaneFrameVectors_orthonormal (unit : ‖V‖ = 1) :
    Orthonormal ℝ (referencePlaneFrameVectors unit) := by
  rw [orthonormal_iff_ite]
  have n1 := referencePlane_coords_normal unit 1
  have nI := referencePlane_coords_normal unit I
  have n1' : ⟪V, (normalReferencePlaneCoordinates unit 1 : SurfaceEuclideanSpace)⟫ = 0 := by
    rw [real_inner_comm]; exact n1
  have nI' : ⟪V, (normalReferencePlaneCoordinates unit I : SurfaceEuclideanSpace)⟫ = 0 := by
    rw [real_inner_comm]; exact nI
  have m1 : ‖(normalReferencePlaneCoordinates unit 1 : SurfaceEuclideanSpace)‖ = 1 := by
    have h := (normalReferencePlaneCoordinates unit).norm_map 1
    rw [norm_one] at h
    exact h
  have mI : ‖(normalReferencePlaneCoordinates unit I : SurfaceEuclideanSpace)‖ = 1 := by
    have h := (normalReferencePlaneCoordinates unit).norm_map I
    rw [Complex.norm_I] at h
    exact h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [referencePlaneFrameVectors, referencePlane_coords_inner, Complex.inner, n1, nI, n1', nI',
      unit, m1, mI]

/-- The orthonormal basis `(coords 1, coords i, V)`. -/
def referencePlaneFrame (unit : ‖V‖ = 1) : OrthonormalBasis (Fin 3) ℝ SurfaceEuclideanSpace :=
  OrthonormalBasis.mk (referencePlaneFrameVectors_orthonormal unit)
    (le_of_eq ((referencePlaneFrameVectors_orthonormal unit).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp)).symm)

theorem referencePlaneFrame_apply (unit : ‖V‖ = 1) (i : Fin 3) :
    referencePlaneFrame unit i = referencePlaneFrameVectors unit i := by
  simp [referencePlaneFrame]

/-- The orthogonal change of coordinates of `ℝ³` into the frame. -/
def referencePlaneFrameMap (unit : ‖V‖ = 1) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  surfaceCartesianEquiv.symm.trans
    ((referencePlaneFrame unit).repr.toContinuousLinearEquiv.trans surfaceCartesianEquiv)

theorem referencePlaneFrameMap_apply (unit : ‖V‖ = 1) (v : Fin 3 → ℝ) (i : Fin 3) :
    referencePlaneFrameMap unit v i = ⟪referencePlaneFrameVectors unit i, coordinateToEuclidean v⟫ := by
  have e : surfaceCartesianEquiv.symm v = coordinateToEuclidean v := rfl
  simp only [referencePlaneFrameMap, ContinuousLinearEquiv.trans_apply, e,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← referencePlaneFrame_apply unit i, ← OrthonormalBasis.repr_apply_apply]
  rfl

theorem referencePlaneFrameMap_orthogonal (unit : ‖V‖ = 1) (u v : Fin 3 → ℝ) :
    referencePlaneFrameMap unit u ⬝ᵥ referencePlaneFrameMap unit v = u ⬝ᵥ v := by
  have hdot (a b : Fin 3 → ℝ) : a ⬝ᵥ b = ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ := by
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm]
  rw [hdot, hdot]
  have e (w : Fin 3 → ℝ) : coordinateToEuclidean (referencePlaneFrameMap unit w) =
      (referencePlaneFrame unit).repr (coordinateToEuclidean w) := by
    simp only [referencePlaneFrameMap, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact surfaceEuclidean_toCartesian _
  rw [e, e, LinearIsometryEquiv.inner_map_map]

/-- **Graphs over a reference plane are classical minimal graphs.** -/
theorem referencePlane_minimal_graph {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ‖V‖ = 1) {x : SurfaceEuclideanSpace} {f : ℂ → M} {U : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ w ∈ U, ContDiffAt ℝ ∞ (Y ∘ f) w)
    (projection : ∀ w ∈ U, (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f w)) - x) = normalReferencePlaneCoordinates unit w) :
    ∀ w ∈ U, ContDiffAt ℝ ∞ (fun z => ⟪coordinateToEuclidean (Y (f z)) - x, V⟫) w ∧
      MinimalGraphEquation (fun z => ⟪coordinateToEuclidean (Y (f z)) - x, V⟫) w := by
  intro w hw
  set u : ℂ → ℝ := fun z => ⟪coordinateToEuclidean (Y (f z)) - x, V⟫ with hu
  have smoothU : ContDiffAt ℝ ∞ u w :=
    ((coordinateToEuclidean.contDiff.contDiffAt.comp w (smooth w hw)).sub contDiffAt_const).inner
      ℝ contDiffAt_const
  refine ⟨smoothU, ?_⟩
  let L := referencePlaneFrameMap unit
  let o : Fin 3 → ℝ := -L (surfaceCartesianEquiv x)
  have identity : ∀ z ∈ U, o + L (Y (f z)) = euclideanGraph u z := by
    intro z hz
    have hq := congrArg (fun a : normalReferencePlane V => (a : SurfaceEuclideanSpace))
      (projection z hz)
    simp only [normalReferencePlane_projection unit] at hq
    have decomp : coordinateToEuclidean (Y (f z)) - x =
        (normalReferencePlaneCoordinates unit z : SurfaceEuclideanSpace) +
          ⟪coordinateToEuclidean (Y (f z)) - x, V⟫ • V := by
      rw [← hq]
      simp [fixedNormalProjection, real_inner_comm V]
    have lin : o + L (Y (f z)) = L (Y (f z) - surfaceCartesianEquiv x) := by
      simp only [o, map_sub]; abel
    rw [lin]
    ext i
    rw [referencePlaneFrameMap_apply, map_sub, surfaceEuclidean_toCartesian, decomp]
    fin_cases i
    · simp [referencePlaneFrameVectors, euclideanGraph, inner_add_right, inner_smul_right,
        referencePlane_coords_inner, referencePlane_coords_normal, Complex.inner]
    · simp [referencePlaneFrameVectors, euclideanGraph, inner_add_right, inner_smul_right,
        referencePlane_coords_inner, referencePlane_coords_normal, Complex.inner]
    · have hVz : ⟪V, (normalReferencePlaneCoordinates unit z : SurfaceEuclideanSpace)⟫ = 0 := by
        rw [real_inner_comm]; exact referencePlane_coords_normal unit z
      simp [referencePlaneFrameVectors, euclideanGraph, inner_add_right, inner_smul_right,
        real_inner_comm V, hVz, unit, hu]
  have hmin : coordinateMeanCurvature (Y ∘ f) w = 0 :=
    embedded_minimal_surface_parameter embedded regular minimal (smooth w hw)
  have hmin' : coordinateMeanCurvature (fun z => o + L ((Y ∘ f) z)) w = 0 :=
    coordinate_minimal_orthogonal_affine L (referencePlaneFrameMap_orthogonal unit) o hmin
  have germ : (fun z => o + L ((Y ∘ f) z)) =ᶠ[𝓝 w] euclideanGraph u := by
    filter_upwards [openU.mem_nhds hw] with z hz
    exact identity z hz
  rw [coordinateMeanCurvature_congr germ] at hmin'
  exact (euclideanGraph_zero_mean_curvature_iff (smoothU.of_le (by norm_num))).mp hmin'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.referencePlane_minimal_graph
