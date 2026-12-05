import TwoAxisHelicoid.PaperSparseMovingSlabsAndOneBoundedGaussLatitudeGiveAllWeierstrassPolesOnAProperlyRotatedUnmarkedSurface
import TwoAxisHelicoid.PositionalDoublePoleEndGraph
import TwoAxisHelicoid.PaperGaussianFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- On a genuine filled end, once the height has its double pole, the full
paper poles in all compatible charts are equivalent to uniformly bounded
Gaussian curvature near the puncture. -/
theorem a_height_double_pole_makes_a_uniform_original_curvature_bound_equivalent_to_all_end_weierstrass_poles
    {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
    ((∃ B:ℝ, 0≤B ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), |chartGaussianCurvature Y z|≤B) ↔
      ∀ D:PuncturedComplexEnd M, D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M → PaperEndWeierstrassPoles N D) := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh ho
  constructor
  · rintro ⟨B,bp,curv⟩
    obtain ⟨mg,og⟩ := bounded_gaussian_curvature_on_one_prescribed_actual_gauss_latitude_forces_the_logarithmic_double_pole hM normal hS E hE hh ho 0 ⟨B,bp,curv.mono fun _ h _=>h⟩
    exact actual_double_poles_in_one_filled_chart_give_paper_end_weierstrass_poles_in_all_charts hM normal hS E hE hh ho mg og
  intro poles
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have he := harmonic_immersion_chart_maximal charts hE
  have rs : RegularImmersionChart F E.coord := by
    intro z hz
    have q := he z hz
    exact ⟨(analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (q.1 j))).contDiffAt,q.2.2⟩
  have area {z : ℂ} (hz : z∈E.coord.target) : coordinateMeanCurvature Y z=0 := by
    have q := he z hz
    have ha := spatial_harmonic_of_coordinates q.1
    have ⟨a,b⟩ := (conformalCoordinateDerivatives_iff_dot ((rs z hz).1.differentiableAt (by norm_num))).mp q.2.1
    exact conformal_harmonic_coordinate_mean_curvature_zero ha rfl a.symm b
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have we : paperChartOmega N E.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Y :=
    (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈E.coord.target from target).mono fun z hz=>(paper_chart_coefficients_actual hM hS normal.continuous normal.unit E.coord hE z hz).2.2
  obtain ⟨_,_,_,mg,og,_⟩:=poles E hE
  let endData : GeometricDoublePoleEnd F := ⟨E,hE,hh,ho,mg.congr we,(meromorphicOrderAt_congr we).symm.trans og⟩
  obtain ⟨b,bn,bound⟩:=geometric_double_pole_end_shape_bound charts endData
  refine ⟨b^2,sq_nonneg _,?_⟩
  filter_upwards [target,E.from_zero.eventually bound] with z hz small
  obtain ⟨_,shape⟩:=small
  change ∀ v:ℂ, ‖fderiv ℝ (euclideanUnitChartNormal Y) (E.coord (E.coord.symm z)) v‖ ≤ b*‖coordinateToEuclidean (fderiv ℝ Y (E.coord (E.coord.symm z)) v)‖ at shape
  rw [E.coord.right_inv hz] at shape
  have sk := minimal_chart_gaussian_shape_identity rs hz (area hz) 1
  let D := ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖
  let A := ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖
  let K := chartGaussianCurvature Y z
  change A^2= -K*D^2 at sk
  have dn : 0<D := by
    apply norm_pos_iff.mpr
    intro eq
    have e : fderiv ℝ Y z 1=0 := congrArg WithLp.ofLp eq
    exact one_ne_zero ((rs z hz).2 (e.trans (map_zero _).symm))
  have kn : 0≤ -K := nonneg_of_mul_nonneg_left (by rw [←sk];exact sq_nonneg _) (sq_pos_of_pos dn)
  have boundA : A≤b*D := shape 1
  have boundA2 : A^2≤(b*D)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg bn dn.le)).mpr boundA
  rw [mul_pow,sk] at boundA2
  change |K|≤b^2
  rw [abs_of_nonpos (by linarith : K≤0)]
  exact (le_of_mul_le_mul_right boundA2 (sq_pos_of_pos dn))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_height_double_pole_makes_a_uniform_original_curvature_bound_equivalent_to_all_end_weierstrass_poles
