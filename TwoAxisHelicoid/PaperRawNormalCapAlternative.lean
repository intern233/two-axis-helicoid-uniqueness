import TwoAxisHelicoid.PaperRawPolarCurvatureAlternative
import TwoAxisHelicoid.PaperNormalPolarCaps
import TwoAxisHelicoid.PaperActualChartWeierstrass
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- To control the Gauss meromorphic alternative one only needs a physical
curvature bound on the subset where the actual chosen unit normal belongs
to sufficiently small caps about the vertical directions. -/
theorem raw_height_and_normal_cap_curvature_gauss_alternative {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
    (∃ ν C : ℝ, ν<1 ∧ 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), ν≤|(N (E.coord.symm z : E3)) 2| → |chartGaussianCurvature Y z|≤C) →
    MeromorphicAt (immersionGaussMap Y) 0 ∨ (MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ)) := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh ho curvature
  obtain ⟨ν,C₀,v,cpos,cap⟩ := curvature
  obtain ⟨T,into⟩ := large_log_gauss_in_polar_caps v
  apply raw_height_and_polar_curvature_gauss_alternative hM normal hS E hE hh ho
  refine ⟨T,C₀,cpos,?_⟩
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  filter_upwards [target,cap,never] with z hz base non
  intro high
  apply base
  let n := N (E.coord.symm z : E3)
  have eq : stereoGauss n=immersionGaussMap Y z :=
    (paper_maximal_chart_weierstrass hM hS normal.continuous normal.unit E.coord hE z hz).2
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have hn : stereoGauss n≠0 := eq ▸ nullGauss_ne_zero_of_height
    (immersionComplexCoefficient_null (harmonic_immersion_chart_maximal charts hE z hz).2.1) non
  exact into n (normal.unit _ (E.coord.symm z).2) hn (by simpa only [eq] using high)

end TwoAxisHelicoid.Paper
