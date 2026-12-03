import TwoAxisHelicoid.PaperUnitGaussHeightLimit
import TwoAxisHelicoid.PaperNonplanarProjection
import TwoAxisHelicoid.PaperVerticalGaussWitness
import TwoAxisHelicoid.ThreeCoordinateEndPeriods

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- On the raw paper surface in any prescribed induced conformal structure, a
vertical straight axis and a height double pole force Gauss norms to be arbitrarily
large toward the puncture. No spiral, univalence or prior Gauss-pole hypothesis is used. -/
theorem paper_vertical_axis_forces_unbounded_gauss {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) (vertical : x3Axis⊆M) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
    ∀ K : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), K < ‖immersionGaussMap Y z‖ := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh ho K
  by_contra bound
  have bd : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖immersionGaussMap Y z‖ ≤ K := by
    simpa only [Filter.not_frequently,not_lt] using bound
  obtain ⟨s,hs⟩ := hM
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans s.topologicalType
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace M := top.symm.surjective.connectedSpace top.symm.continuous
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have clM : IsClosed M := hs ▸ emb.isClosed_range
  have cl : IsClosedEmbedding F := C.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have axis (t : ℝ) : (![0,0,t] : Fin 3 → ℝ) ∈ range F :=
    ⟨⟨coordinateToEuclidean ![0,0,t],vertical ⟨t,rfl⟩⟩,rfl⟩
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  obtain ⟨v,tv,reg,symmetry⟩ := vertical_axis_reciprocal_gauss_witness F cl charts axis E hE never
  obtain ⟨G,aG,germ,unit⟩ := bounded_reflected_gauss_extends_as_unit
    (reg.mono fun _ h => h.2.differentiableAt) ⟨K,bd⟩ tv symmetry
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
  obtain ⟨a,b,l,pos,lim⟩ := horizontal_limit_of_extended_unit_gauss Y aG unit germ
    (reg.mono fun _ h => h.1) hh ho P data
  have old : E.coord.source∈cocompact M := by
    simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have tc : Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,by filter_upwards [old] with p h using E.coord_ne_zero h⟩
  have actual : Tendsto (fun p : M => a*F p 0+b*F p 1) (cocompact M) (𝓝 l) := by
    apply (lim.comp tc).congr'
    filter_upwards [old] with p h
    simp only [Y,Function.comp_apply,E.coord.left_inv h]
  have jt : Tendsto j (cocompact s.carrier) (cocompact M) := j.map_cocompact.le
  exact s.no_finite_horizontal_projection pos l (actual.comp jt)

end TwoAxisHelicoid.Paper
