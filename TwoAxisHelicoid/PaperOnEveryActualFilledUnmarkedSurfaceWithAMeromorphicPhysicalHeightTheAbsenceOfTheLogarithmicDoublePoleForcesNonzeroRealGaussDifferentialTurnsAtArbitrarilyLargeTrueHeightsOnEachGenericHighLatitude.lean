import TwoAxisHelicoid.PaperAnEssentialGaussLogarithmWhoseTrueHeightEscapesOnEveryStrictLatitudeHasRegularRealDifferentialTurningPointsAtArbitrarilyLargeHeightOnEveryGenericHighLevel
import TwoAxisHelicoid.PaperTheTruePhysicalVerticalHeightEscapesEveryCompactIntervalOnEachExactStrictLogarithmicGaussLevelInAnyActualEndWithAMeromorphicHeightPole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology Manifold ContDiff
/-- For every genuine unmarked surface and its actual chart, a failure of
the logarithmic double pole forces regular real Gauss derivative turns
on almost every sufficiently high fixed latitude, at unbounded physical
heights. The differential of the height is only assumed meromorphic. -/
theorem on_any_unmarked_original_surface_with_a_meromorphic_vertical_height_differential_the_absence_of_the_logarithmic_gauss_double_pole_forces_nonzero_real_gauss_derivative_turns_at_arbitrarily_large_physical_heights_on_each_generic_high_latitude
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 →
    (¬(MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ))) →
    ∀r>0,∃C>0,∃B:Set ℝ,B.Countable ∧ ∀c>C,c∉B → ∀T:ℝ,∃z∈E.coord.target,
      0<‖z‖ ∧ ‖z‖<r ∧ Real.log ‖immersionGaussMap Y z‖=c ∧ T < |Y z 2| ∧
      immersionComplexCoefficient Y z 2≠0 ∧ immersionGaussLogDerivative Y z≠0 ∧
      (immersionGaussLogDerivative Y z/immersionComplexCoefficient Y z 2).im=0:=by
  let _:=S
  let _:=hS.1
  intro E he Y hm bad r rp
  have ord:meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ):=by
    obtain ⟨target0,_,_,_,_⟩:=raw_annular_horizontal_chart_data raw normal hS E he
    have vert:paperChartDirectionalHeight N E.coord e3 =ᶠ[𝓝[≠](0:ℂ)] fun z=>immersionComplexCoefficient Y z 2:=by
      filter_upwards [target0] with z hz
      have eq:=paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz e3
      simpa [e3,coordinateToEuclidean,Fin.sum_univ_three,Y] using eq
    have en:e3≠0:=fun h=>by have eq:=congrArg (fun v:E3=>v 2) h;norm_num [e3,coordinateToEuclidean] at eq
    rw [←meromorphicOrderAt_congr vert]
    exact any_nonzero_physical_directional_height_differential_extending_meromorphically_in_any_genuine_puncture_chart_of_an_unmarked_original_surface_has_a_pole_of_order_exactly_two raw normal hS E he e3 en (hm.congr vert.symm)
  obtain ⟨target,_,_,_,P,measures⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let H:=P 2
  have hd:deriv H=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>immersionComplexCoefficient Y z 2):=(measures 2).mono fun _ h=>h.2.deriv
  obtain ⟨hmH,_,ho⟩:=meromorphic_primitive_order_of_negative_derivative
    ((measures 2).mono fun _ h=>h.2.differentiableAt) (hm.congr hd.symm)
    ((meromorphicOrderAt_congr hd).trans ord) (by decide)
  have simple:meromorphicOrderAt H 0=((-1:ℤ):WithTop ℤ):=by simpa using ho
  obtain ⟨J,logEq⟩:=raw_unmarked_simple_height_pole_gives_gauss_log raw normal hS E he H hmH simple ((measures 2).mono fun _ h=>h.1)
  have eqLog:immersionGaussMap Y=ᶠ[𝓝[≠] (0:ℂ)] (fun z=>exp (J z)):=logEq.mono fun _ h=>h.2
  have dJ:deriv J=ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Y:=by
    filter_upwards [logEq,punctured_germ_eventually_local eqLog] with z pair loc
    unfold immersionGaussLogDerivative
    rw [pair.2,loc.deriv_eq,(pair.1.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp
  have ess:¬MeromorphicAt J 0:=by
    intro mj
    have gm:=mj.deriv.congr dJ
    exact bad ⟨gm,raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ord gm⟩
  have esc:=on_a_true_conformally_filled_end_with_a_physical_height_pole_the_absolute_vertical_height_escapes_each_compact_interval_on_every_strict_positive_gauss_logarithm_level raw normal hS E he H J hmH (by rw [simple]; decide) ((measures 2).mono fun _ h=>h.1) eqLog
  have ah0:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ H z:=hmH.eventually_analyticAt
  have nonzero:∀ᶠ z in 𝓝[≠](0:ℂ),immersionComplexCoefficient Y z 2≠0:=by
    rcases hm.eventually_eq_zero_or_eventually_ne_zero with zero|ok
    · have e:=meromorphicOrderAt_eq_top_iff.mpr zero
      rw [ord] at e
      contradiction
    · exact ok
  have dom:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ J z ∧ AnalyticAt ℂ H z ∧ z∈E.coord.target ∧ ‖z‖<r ∧
      (H z).re=Y z 2 ∧ immersionGaussMap Y z=exp (J z) ∧
      deriv J z=immersionGaussLogDerivative Y z ∧ deriv H z=immersionComplexCoefficient Y z 2 ∧ immersionComplexCoefficient Y z 2≠0:=by
    filter_upwards [logEq,ah0,target,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp),measures 2,dJ,hd,nonzero] with z je ha tz size h dj dx n
    exact ⟨je.1,ha,tz,mem_ball_zero_iff.mp size,h.1,je.2,dj,dx,n⟩
  obtain ⟨t,tp,tdata⟩:=Metric.mem_nhdsWithin_iff.mp dom
  have data(z:ℂ)(hz:0<‖z‖ ∧ ‖z‖<t):=_root_.id (tdata (show z∈ball (0:ℂ) t ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp hz.1⟩))
  obtain ⟨C,Cp,B,bc,marks⟩:=an_essential_holomorphic_logarithm_on_a_punctured_disk_whose_real_height_escapes_on_each_strict_level_has_genuine_regular_turns_at_arbitrarily_large_heights_on_every_generic_high_level tp J H ess (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1) esc
  refine ⟨C,Cp,B,bc,?_⟩
  intro c cb good T
  obtain ⟨z,zp,zt,same,hi,nj,realRatio⟩:=marks c cb good T
  obtain ⟨_,_,tz,sz,mh,eg,jd,hdz,hn⟩:=data z ⟨zp,zt⟩
  refine ⟨z,tz,zp,sz,by rw [eg,norm_exp,Real.log_exp,same],mh ▸ hi,hn,jd ▸ nj,?_⟩
  rw [←jd,←hdz,←inv_div]
  rw [Complex.inv_im,realRatio,neg_zero,zero_div]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_unmarked_original_surface_with_a_meromorphic_vertical_height_differential_the_absence_of_the_logarithmic_gauss_double_pole_forces_nonzero_real_gauss_derivative_turns_at_arbitrarily_large_physical_heights_on_each_generic_high_latitude
