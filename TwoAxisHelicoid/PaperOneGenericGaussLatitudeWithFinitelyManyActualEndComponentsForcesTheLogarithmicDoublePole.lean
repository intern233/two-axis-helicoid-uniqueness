import TwoAxisHelicoid.PaperOneFinitelyPartitionedRegularLevelOfAPuncturedHolomorphicHeightGivesMeromorphicExtension
import TwoAxisHelicoid.PaperRawQualitativeLogOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff

/-- A single regular connected-component count on one chosen Gauss
latitude in the actual puncture chart suffices. There is no chart cover,
curvature bound, or assumption about a logarithm of the Gauss map. -/
theorem one_finitely_partitioned_generic_level_of_the_actual_gauss_norm_forces_its_logarithmic_double_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0→
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ)→
    ∃t>0,∀r∈Ioc (0:ℝ) t,
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<r}
    let u:=fun z:Ω=>Real.log ‖immersionGaussMap Y z‖
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,
    (range (connectedComponent : (u ⁻¹' {c})→Set (u ⁻¹' {c}))).Finite→
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he Y hm ord
  obtain ⟨_,_,_,_,P,measures⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let H:=P 2
  have hd:deriv H=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>immersionComplexCoefficient Y z 2):=(measures 2).mono fun _ h=>h.2.deriv
  obtain ⟨hmH,_,ho⟩:=meromorphic_primitive_order_of_negative_derivative
    ((measures 2).mono fun _ h=>h.2.differentiableAt) (hm.congr hd.symm)
    ((meromorphicOrderAt_congr hd).trans ord) (by decide)
  have simple:meromorphicOrderAt H 0=((-1:ℤ):WithTop ℤ):=by simpa using ho
  obtain ⟨J,logEq⟩:=raw_unmarked_simple_height_pole_gives_gauss_log raw normal hS E he H hmH simple ((measures 2).mono fun _ h=>h.1)
  obtain ⟨t,tp,localJ⟩:=Metric.mem_nhdsWithin_iff.mp logEq
  have data(z:ℂ)(hz:0<‖z‖ ∧ ‖z‖<t):AnalyticAt ℂ J z ∧ immersionGaussMap Y z=exp (J z):=
    localJ (show z∈ball (0:ℂ) t ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩)
  have realJ(z:ℂ)(hz:0<‖z‖ ∧ ‖z‖<t):(J z).re=Real.log ‖immersionGaussMap Y z‖:=by
    rw [(data z hz).2,norm_exp,Real.log_exp]
  have eqLog:immersionGaussMap Y=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>exp (J z)):=logEq.mono fun _ h=>h.2
  have dJ:deriv J=ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Y:=by
    filter_upwards [logEq,punctured_germ_eventually_local eqLog] with z pair loc
    unfold immersionGaussLogDerivative
    rw [pair.2,loc.deriv_eq,(pair.1.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp
  refine ⟨t,tp,?_⟩
  intro r rr Ω u
  have mforall(mj:MeromorphicAt J 0):MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ):=by
    have gm:=mj.deriv.congr dJ
    exact ⟨gm,raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ord gm⟩
  by_cases mj:MeromorphicAt J 0
  · exact ⟨∅,countable_empty,fun _ _ _=>mforall mj⟩
  have an:AnalyticOnNhd ℂ J Ω:=fun z hz=>(data z ⟨hz.1,hz.2.trans_le rr.2⟩).1
  have all(c:ℝ):∃z:Ω,(J z).re=c:=by
    obtain ⟨z,_,zp,zt,y,_,eq⟩:=an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood J rr.1 an mj univ univ_mem (c:ℂ) I I_ne_zero
    exact ⟨⟨z,zp,zt⟩,by change (J z).re=c; rw [eq];simp⟩
  obtain ⟨a,aa⟩:=all 0
  obtain ⟨b,bb⟩:=all 1
  obtain ⟨B,count,detect⟩:=one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension rr.1 J an ⟨a,b,by rw [aa,bb];norm_num⟩
  have eq:(fun z:Ω=>(J z).re)=u:=funext fun z=>realJ z ⟨z.property.1,z.property.2.trans_le rr.2⟩
  refine ⟨B,count,?_⟩
  intro c cb fin
  exact mforall ((detect c cb).1 (by change (range (connectedComponent : ((fun z:Ω=>(J z).re) ⁻¹' {c})→Set ((fun z:Ω=>(J z).re) ⁻¹' {c}))).Finite;rw [eq];exact fin))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_finitely_partitioned_generic_level_of_the_actual_gauss_norm_forces_its_logarithmic_double_pole
