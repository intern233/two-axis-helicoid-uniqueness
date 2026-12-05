import TwoAxisHelicoid.PaperEveryPossibleMeromorphicHeightAxisHasAPoleOfOrderAtLeastTwoInEveryUnmarkedEndChart
import TwoAxisHelicoid.FiniteGaussChartMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix Manifold ContDiff

/-- A meromorphic height in any nonzero physical direction and of any order
already forces the actual Weierstrass Gauss quotient to have an essential
singularity. The direction may differ from the stereographic axis and the
meromorphic height may be supplied in a different genuine end chart. -/
theorem a_nonzero_meromorphic_height_direction_forces_the_actual_gauss_quotient_to_be_essential_in_every_chart
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ a : E3, a≠0 → MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 →
    ∀ (D : PuncturedComplexEnd M), D.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ D.coord.symm
    ¬ MeromorphicAt (immersionGaussMap Y) 0 := by
  let _ := S
  let _ := hS.1
  intro E he a an ma D hd Y mg
  obtain ⟨d,_,chart⟩ := every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts raw normal hS E he a an ma
  obtain ⟨merA,ordA,_⟩ := chart D hd
  let P := immersionComplexCoefficient Y
  let g := immersionGaussMap Y
  let L := fun z => nullHorizontalMinus (P z)
  let h := paperChartDirectionalHeight N D.coord a
  have hNZ : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z≠0 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero merA).mp
    (by rw [ordA];exact WithTop.coe_ne_top)
  obtain ⟨target,_,_,nul,_⟩ := raw_annular_horizontal_chart_data raw normal hS D hd
  have actual (b : E3) : paperChartDirectionalHeight N D.coord b =ᶠ[𝓝[≠] (0:ℂ)] fun z => (fun j => (b j:ℂ)) ⬝ᵥ P z :=
    (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z∈D.coord.target from target).mono fun z hz => paper_chart_directional_height_actual raw hS normal.continuous normal.unit D.coord hd z hz b
  have vertical : paperChartDirectionalHeight N D.coord e3 =ᶠ[𝓝[≠] (0:ℂ)] fun z => P z 2 := by
    filter_upwards [actual e3] with z eq
    simpa [e3,coordinateToEuclidean,vec3_dotProduct] using eq
  by_cases top : meromorphicOrderAt g 0=⊤
  · have zero := meromorphicOrderAt_eq_top_iff.mp top
    have vh : paperChartDirectionalHeight N D.coord e3 =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
      filter_upwards [vertical,nul,zero] with z ev nn gz
      rw [ev]
      by_contra nz
      exact (nullGauss_ne_zero_of_height nn nz) gz
    have ez : e3≠0 := by intro e; have := congrArg (fun x:E3 => x 2) e; norm_num [e3,coordinateToEuclidean] at this
    obtain ⟨k,_,prop⟩ := every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts raw normal hS D hd e3 ez
      ((MeromorphicAt.const (0:ℂ) 0).congr vh.symm)
    have wrong := (prop D hd).2.1
    rw [(meromorphicOrderAt_congr vh),meromorphicOrderAt_const] at wrong
    simp at wrong
  have gn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mg).mp top
  let U := fun (j : Fin 3) (z : ℂ) => finiteGaussTriple (g z) 1 j
  have um (j : Fin 3) : MeromorphicAt (U j) 0 := by
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with e|e|e <;> subst j
    · change MeromorphicAt (fun z => (1-g z^2)*1/2) 0
      exact (((MeromorphicAt.const 1 0).sub (mg.pow 2)).mul (MeromorphicAt.const 1 0)).div (MeromorphicAt.const 2 0)
    · change MeromorphicAt (fun z => I*(1+g z^2)*1/2) 0
      exact (((MeromorphicAt.const I 0).mul ((MeromorphicAt.const 1 0).add (mg.pow 2))).mul (MeromorphicAt.const 1 0)).div (MeromorphicAt.const 2 0)
    · change MeromorphicAt (fun z => g z*1) 0
      exact mg.mul (MeromorphicAt.const 1 0)
  have rep : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, P z j=U j z*L z := by
    filter_upwards [gn,nul] with z non nn j
    have ln : L z≠0 := fun e => non (by change P z 2/L z=0;rw [e,div_zero])
    have hp := congrFun (null_in_finite_gauss_chart nn ln) j
    change P z j=finiteGaussTriple (g z) (L z) j at hp
    rw [hp]
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with e|e|e <;> subst j <;> change _ = finiteGaussTriple (g z) 1 _ * L z <;> simp [finiteGaussTriple] <;> ring
  let A := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => U j z)
  have am : MeromorphicAt A 0 := by
    simp only [A,vec3_dotProduct]
    exact (((MeromorphicAt.const _ _).mul (um 0)).add ((MeromorphicAt.const _ _).mul (um 1))).add ((MeromorphicAt.const _ _).mul (um 2))
  have mult : h =ᶠ[𝓝[≠] (0:ℂ)] (fun z => A z*L z) := by
    filter_upwards [actual a,rep] with z eq val
    change paperChartDirectionalHeight N D.coord a z=_
    rw [eq]
    simp only [A,vec3_dotProduct,val]
    ring
  have lm : MeromorphicAt L 0 := by
    apply (merA.div am).congr
    filter_upwards [mult,hNZ] with z eq nz
    change h z/A z=L z
    rw [eq] at nz ⊢
    exact mul_div_cancel_left₀ (L z) (left_ne_zero_of_mul nz)
  have measured (j : Fin 3) : MeromorphicAt (fun z => P z j) 0 := ((um j).mul lm).congr (rep.mono fun _ v=>(v j).symm)
  let x : E3 := coordinateToEuclidean ![1,0,0]
  have hx : paperChartDirectionalHeight N D.coord x =ᶠ[𝓝[≠] (0:ℂ)] fun z => P z 0 := by
    filter_upwards [actual x] with z eq
    simpa [x,coordinateToEuclidean,vec3_dotProduct] using eq
  have cross := any_two_meromorphic_physical_height_directions_of_any_unmarked_minimal_punctured_torus_are_parallel raw normal hS D hd x e3
    ((measured 0).congr hx.symm) ((measured 2).congr vertical.symm)
  have bad := congrArg (fun v : E3 => v 1) cross
  norm_num [x,e3,cross3,coordinateToEuclidean,crossProduct] at bad

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_meromorphic_height_direction_forces_the_actual_gauss_quotient_to_be_essential_in_every_chart
