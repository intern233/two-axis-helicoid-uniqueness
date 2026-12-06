import TwoAxisHelicoid.PaperEssentialGrowthAtInfinityForcesAnEntireNonemptyStrictRealPhaseWithConstantBoundaryValueAndClosureOutsideEveryChosenPhysicalHeightDisk
import TwoAxisHelicoid.PaperMeromorphicityInTheReciprocalCoordinateOfAnyTrueExteriorInverseOfASimpleHeightPoleDescendsToTheWholeOriginalPuncture
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceWithASimpleVerticalHeightPoleTheGenuineExteriorGaussLogarithmHasNoWholeRemoteStrictPositiveOrNegativePhaseAtAnyPrescribedPositiveLatitude
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric Filter Topology Bornology
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On the actual filled end of an arbitrary properly embedded unmarked
minimal punctured torus, meromorphicity of the measured vertical height
differential already forces the measured Gauss logarithmic derivative to
extend, and its pole has exactly order two in that same oriented chart. -/
theorem on_every_actual_filled_unmarked_surface_meromorphicity_of_the_vertical_height_differential_alone_forces_the_actual_gauss_logarithmic_double_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0→
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he Y hm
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
  obtain ⟨K,kt,_,left,right,exclude⟩:=
    on_an_unmarked_original_surface_with_a_simple_physical_height_pole_the_actual_exterior_gauss_logarithm_has_no_whole_remote_phase_of_either_sign_at_every_strictly_positive_latitude raw normal hS E he H J hmH simple ((measures 2).mono fun _ h=>h.1) eqLog
  let A:=J ∘ K
  have hol:∀ᶠ w in cobounded ℂ,AnalyticAt ℂ A w:=by
    filter_upwards [right,kt.eventually (logEq.mono fun _ h=>h.1)] with w h j
    exact j.comp h.2
  obtain ⟨R,_,ready⟩:=hasBasis_cobounded_norm.mem_iff.mp hol
  have ext:MeromorphicAt (fun t:ℂ=>A t⁻¹) 0:=by
    by_contra ess
    obtain ⟨D,dp,B,bc,all⟩:=an_essential_holomorphic_singularity_at_infinity_forces_nonempty_open_strict_real_phases_wholly_outside_every_chosen_height_disk_with_one_common_high_regular_boundary_value A (R:=R) (fun w hw=>ready (show R<‖w‖ from hw).le) ess
    obtain ⟨c,cgood,high⟩:=(bc.dense_compl ℝ).exists_mem_open (isOpen_Ioi (a:=D)) nonempty_Ioi
    have cp:0<c:=dp.trans high
    obtain ⟨T,_,kill⟩:=exclude c cp
    obtain ⟨U,op,non,far,edge,sign⟩:=all c high cgood T
    exact non.ne_empty (kill U op far edge sign)
  have trueJ:=meromorphic_extension_in_the_reciprocal_coordinate_of_any_genuine_inverse_of_a_simple_height_pole_descends_to_the_original_puncture hmH simple left ext
  have actual:=trueJ.deriv.congr dJ
  exact ⟨actual,raw_meromorphic_gauss_differential_order_of_height_double_pole raw normal hS E he hm ord actual⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_actual_filled_unmarked_surface_meromorphicity_of_the_vertical_height_differential_alone_forces_the_actual_gauss_logarithmic_double_pole
