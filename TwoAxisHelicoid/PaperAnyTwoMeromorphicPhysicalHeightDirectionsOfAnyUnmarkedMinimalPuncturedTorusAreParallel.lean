import TwoAxisHelicoid.PaperAnEmbeddedMeromorphicNullSpatialEndHasAConvergentNonzeroPhysicalHeight
import TwoAxisHelicoid.PaperMeromorphicDirections
import TwoAxisHelicoid.OneSidedDiskRigidFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff Matrix

/-- Every actual nonzero linear height fails to have a finite limit in any
punctured end chart of an unmarked embedded minimal punctured torus. -/
theorem no_finite_limit_of_any_nonzero_physical_height_in_a_raw_puncture
    {M : Set E3} (hm : IsEmbeddedMinimalPuncturedTorus M) (E : PuncturedComplexEnd M)
    (w : Fin 3 → ℝ) (wn : w≠0) (l : ℝ) :
    ¬ Tendsto (fun z => w ⬝ᵥ WithLp.ofLp (E.coord.symm z:E3)) (𝓝[≠] (0:ℂ)) (𝓝 l) := by
  intro lim
  let X := fun q:M=>WithLp.ofLp (q:E3)
  obtain ⟨surf,hs⟩ := hm
  let emb := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp surf.closedEmbedding
  let j : surf.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have src : E.coord.source∈cocompact M := by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have tc := E.to_punctured_zero
  have transferred : Tendsto (fun p : M => w ⬝ᵥ X p) (cocompact M) (𝓝 l) := by
    apply (lim.comp tc).congr'
    filter_upwards [src] with p hp
    simp only [Function.comp_apply,E.coord.left_inv hp,X]
  have wn' : coordinateToEuclidean w≠0 := fun e => wn (congrArg WithLp.ofLp e)
  apply surf.no_finite_nonzero_projection (coordinateToEuclidean w) wn' l
  apply (transferred.comp j.isClosedEmbedding.tendsto_cocompact).congr'
  apply Eventually.of_forall
  intro p
  exact (disk_cartesian_inner w (surf.position p)).symm

/-- In any filled chart of any original unmarked embedded minimal punctured
torus, all physical directions with meromorphic height differential are
parallel. No contained lines, prescribed limit axis, or pole orders are needed. -/
theorem any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀a b:E3,MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
      MeromorphicAt (paperChartDirectionalHeight N E.coord b) 0 → cross3 a b=0:=by
  let _:=S
  let _:=hS.1
  intro E he a b ma mb
  by_contra cross
  let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
  let P:=immersionComplexCoefficient Y
  have charts:∀e∈atlas ℂ M,HarmonicImmersionChart (fun q:M=>WithLp.ofLp (q:E3)) e:=by
    intro c hc w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic hm hS normal.continuous normal.unit c hc
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have reg:=target.mono fun z hz=>harmonic_immersion_chart_maximal charts he z hz
  have equal(d:E3):(paperChartDirectionalHeight N E.coord d)=ᶠ[𝓝[≠](0:ℂ)] (fun z=>(fun j=>(d j:ℂ)) ⬝ᵥ P z):=
    target.mono fun _ h=>paper_chart_directional_height_actual hm hS normal.continuous normal.unit E.coord he _ h d
  have ind:crossProduct (WithLp.ofLp a) (WithLp.ofLp b)≠0:=by
    intro h
    exact cross (by rw [cross3,h];rfl)
  have all:=two_independent_real_meromorphic_projections_of_a_holomorphic_null_curve_force_all_coordinates
    (P:=P) (reg.mono fun _ r j=>(scalarComplexCoefficient_analyticAt (r.1 j)).differentiableAt)
    (reg.mono fun _ r=>immersionComplexCoefficient_null r.2.1) (WithLp.ofLp a) (WithLp.ofLp b) ind
    (ma.congr (equal a)) (mb.congr (equal b))
  obtain ⟨ts,inj,_,nul,F,measure⟩ := raw_annular_horizontal_chart_data hm normal hS E he
  have data (i : Fin 3) := measure i
  have hder (i : Fin 3) : deriv (F i) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => P z i) := (data i).mono fun _ h=>h.2.deriv
  have pos (i : Fin 3) : MeromorphicAt (F i) 0 := meromorphic_primitive_of_meromorphic_derivative
    ((data i).mono fun _ h=>h.2.differentiableAt) ((all i).congr (hder i).symm)
  let X := fun q:M => WithLp.ofLp (q:E3)
  have cx : Continuous X := surfaceCartesianEquiv.continuous.comp continuous_subtype_val
  have cy : ContinuousOn Y E.coord.target := cx.comp_continuousOn E.coord.continuousOn_symm
  have meas : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, Y z j=(F j z).re := by
    rw [Filter.eventually_all]
    exact fun j => (data j).mono fun _ h=>h.1.symm
  have nil : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (fun j => deriv (F j) z) := by
    filter_upwards [nul,hder 0,hder 1,hder 2] with z nn e0 e1 e2
    change deriv (F 0) z^2+deriv (F 1) z^2+deriv (F 2) z^2=0
    rw [e0,e1,e2]
    exact nn
  obtain ⟨w,wn,l,lim⟩ := a_meromorphic_null_spatial_primitive_on_an_embedded_end_has_a_finite_normal_height_limit F Y ts inj cy pos
    (fun j => (data j).mono fun _ h=>h.2.differentiableAt) meas nil
  exact no_finite_limit_of_any_nonzero_physical_height_in_a_raw_puncture hm E w wn l lim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel

#print axioms TwoAxisHelicoid.Paper.no_finite_limit_of_any_nonzero_physical_height_in_a_raw_puncture
