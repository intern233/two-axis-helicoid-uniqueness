import TwoAxisHelicoid.PaperRawUnboundedGauss
import TwoAxisHelicoid.PaperGaussNonzeroLimit
import TwoAxisHelicoid.PaperPhysicalSpatialLimit
import TwoAxisHelicoid.ThreeCoordinateEndPeriods

set_option maxHeartbeats 450000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- On the genuine raw surface a height double pole precludes a finite
nonzero analytic extension of the stereographic Gauss map, without
assuming a line or a symmetry. -/
theorem raw_height_pole_excludes_finite_nonzero_gauss {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
    ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 → G =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussMap Y → G 0 = 0 := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh ho G aG germ
  by_contra nz
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have null : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos)] with z ne small
    have r := harmonic_immersion_chart_maximal charts hE z (E.mem_target_of_ball_ne small ne)
    exact immersionComplexCoefficient_null r.2.1
  have target : E.coord.target = {z : ℂ | 0<‖z‖ ∧ ‖z‖<E.radius} := by
    rw [E.target_eq]
    ext z
    simp only [Set.mem_sdiff,mem_ball_zero_iff,mem_singleton_iff,mem_ofPred_eq,norm_pos_iff]
    tauto
  obtain ⟨t,tp,_,P,raw,_⟩ := paper_three_annular_coordinate_periods ⟨s,hs⟩ normal hS
    E.coord 0 E.radius le_rfl E.radius_pos hE E.compact_core target (by simpa only [norm_zero] using E.to_zero.norm)
  have data (i : Fin 3) : ∀ᶠ z in 𝓝[≠] (0:ℂ), (P i z).re=Y z i ∧
      HasDerivAt (P i) (immersionComplexCoefficient Y z i) z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) tp)] with z nz small
    exact raw i z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp small)
  obtain ⟨V,l,pos,lim⟩ := spatial_limit_of_extended_nonzero_gauss Y aG nz germ null hh ho P data
  have old : E.coord.source∈cocompact M := by
    simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have tc : Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,by filter_upwards [old] with p h using E.coord_ne_zero h⟩
  have actual : Tendsto (fun p : M => inner ℝ V (coordinateToEuclidean (F p))) (cocompact M) (𝓝 l) := by
    apply (lim.comp tc).congr'
    filter_upwards [old] with p h
    simp only [Y,Function.comp_apply,E.coord.left_inv h]
  have jt : Tendsto j (cocompact s.carrier) (cocompact M) := j.map_cocompact.le
  apply s.no_finite_nonzero_projection V pos l
  have fj (p : s.carrier) : F (j p) = s.position p := rfl
  apply (actual.comp jt).congr'
  exact Filter.Eventually.of_forall (fun p => congrArg (fun v => inner ℝ V (coordinateToEuclidean v)) (fj p))

end TwoAxisHelicoid.Paper
