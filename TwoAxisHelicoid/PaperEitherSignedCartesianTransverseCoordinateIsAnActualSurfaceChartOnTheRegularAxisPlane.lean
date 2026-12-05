import TwoAxisHelicoid.PaperEveryOriginalSheetInOneFullThinBandAlongARegularPlanePathProjectsTransversely
import TwoAxisHelicoid.PaperAxesPlaneProjectionOpenChart
import TwoAxisHelicoid.PaperScaledPhysicalChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- In the plane of the two axes, either signed transverse coordinate can
be used as the imaginary part of an actual material chart at a regular seed. -/
theorem either_signed_coordinate_in_the_axes_plane_is_the_imaginary_part_of_a_material_chart
    (s : PaperSurface) {N : E3 → E3} (normal : IsGeometricUnitNormalField s.image N)
    (p : s.carrier) (transverse : inner ℝ e2 (N (coordinateToEuclidean (s.position p))) ≠ 0)
    (k : Fin 3) (axis : k = 0 ∨ k = 2) (b : ℝ) (nz : b ≠ 0) :
    ∃ f : OpenPartialHomeomorph s.carrier ℂ, p ∈ f.source ∧ ∀ q ∈ f.source,
      (f q).im = b * s.position q k := by
  let ν := N (coordinateToEuclidean (s.position p))
  have mid : ν 1 ≠ 0 := by
    intro h
    apply transverse
    change inner ℝ e2 ν = 0
    simp [e2,PiLp.inner_apply,Fin.sum_univ_three,h]
  let j : Fin 3 := if k = 0 then 2 else 0
  let e := chartAt ℂ p
  let z := e p
  let Y := s.position ∘ e.symm
  let D := fderiv ℝ Y z
  let P := b • spatialGraphProjection j k
  have ep : p ∈ e.source := mem_chart_source ℂ _
  obtain ⟨smooth,regular⟩ := s.regular_charts p z (e.map_source ep)
  have dy : HasFDerivAt Y D z := (smooth.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨_,_,orth⟩ := original_geometric_normal_in_physical_chart s rfl normal
  have kernel (w : ℂ) (h : P (D w) = 0) : w = 0 := by
    have raw : spatialGraphProjection j k (D w) = 0 := (smul_eq_zero.mp h).resolve_left nz
    have j0 : D w j = 0 := congrArg Complex.re raw
    have k0 : D w k = 0 := congrArg Complex.im raw
    have pair : D w 0 = 0 ∧ D w 2 = 0 := by
      rcases axis with a|a
      · simpa [j,a] using And.intro k0 j0
      · simpa [j,a] using And.intro j0 k0
    have hperp := orth p w
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply] at hperp
    change D w 0 * ν 0 + D w 1 * ν 1 + D w 2 * ν 2 = 0 at hperp
    rw [pair.1,pair.2,zero_mul,zero_mul,zero_add,add_zero] at hperp
    have h1 := (mul_eq_zero.mp hperp).resolve_right mid
    apply regular
    change D w = D 0
    rw [map_zero]
    funext i
    fin_cases i
    · exact pair.1
    · exact h1
    · exact pair.2
  let g := fun v => P (Y v)
  have dg : HasFDerivAt g (P.comp D) z := P.hasFDerivAt.comp z dy
  have inj : Injective (P.comp D) := by
    intro x y eq
    apply sub_eq_zero.mp
    apply kernel
    simpa [map_sub] using sub_eq_zero.mpr eq
  let E : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (P.comp D).toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have sd : ContDiffAt ℝ ∞ g z := P.contDiff.contDiffAt.comp z smooth
  have hd : HasStrictFDerivAt g (E : ℂ →L[ℝ] ℂ) z := sd.hasStrictFDerivAt' dg (by simp)
  let d := hd.toOpenPartialHomeomorph g
  refine ⟨e.trans d,⟨ep, hd.mem_toOpenPartialHomeomorph_source⟩,?_⟩
  intro q hq
  change (b • spatialGraphProjection j k (s.position (e.symm (e q)))).im = _
  rw [e.left_inv hq.1, Complex.smul_im]
  rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.either_signed_coordinate_in_the_axes_plane_is_the_imaginary_part_of_a_material_chart
