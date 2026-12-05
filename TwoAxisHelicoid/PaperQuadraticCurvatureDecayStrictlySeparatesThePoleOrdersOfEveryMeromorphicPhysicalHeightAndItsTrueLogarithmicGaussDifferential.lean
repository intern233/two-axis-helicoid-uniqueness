import TwoAxisHelicoid.PaperAnyMeromorphicPhysicalHeightOnAnUnmarkedFilledEndWithBoundedCurvatureOnJustOneGaussLatitudeForcesAMeromorphicLogarithmicGaussDifferential
import TwoAxisHelicoid.PaperAnEssentialPuncturedHolomorphicUnitWithMeromorphicLogarithmicDifferentialHasAnExplicitPolarExponentialFactorAndAGenuineLogarithmicPole
import TwoAxisHelicoid.PaperQuadraticCurvatureDecayOnAnyUnmarkedOriginalSurfaceForcesActualGaussianCurvatureToVanishAtEveryChosenConformalFilling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem nonpositive_meromorphic_order_bounds_the_norm_away_from_zero
    {A:ℂ→ℂ}(m:MeromorphicAt A 0)(ord:meromorphicOrderAt A 0≤0):
    ∃c>0,∀ᶠ z in 𝓝[≠](0:ℂ),c≤‖A z‖:=by
  rcases lt_or_eq_of_le ord with neg|zero
  · exact ⟨1,zero_lt_one,(tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg neg)).eventually_ge_atTop 1⟩
  obtain ⟨b,nz,lim⟩:=tendsto_ne_zero_of_meromorphicOrderAt_eq_zero m zero
  exact ⟨‖b‖/2,half_pos (norm_pos_iff.mpr nz),(lim.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr nz))).mono (fun _ h=>h.le)⟩

theorem a_quadratically_curved_unmarked_filled_original_end_with_any_meromorphic_height_has_a_polar_exponential_gauss_map_and_strictly_ordered_actual_poles
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S){C:ℝ}
    (quad:∀p:s.carrier,‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p≤C):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    let h:=fun z=>immersionComplexCoefficient Y z 2
    let g:=immersionGaussMap Y
    MeromorphicAt h 0 →
    ∃(a d n:ℤ)(P:ℂ→ℂ),a<d-1 ∧ d<0 ∧ meromorphicOrderAt h 0=(a:WithTop ℤ) ∧
      MeromorphicAt (logDeriv g) 0 ∧ meromorphicOrderAt (logDeriv g) 0=((d-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt P 0 ∧ meromorphicOrderAt P 0=(d:WithTop ℤ) ∧
      ∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt P (logDeriv g z-(n:ℂ)/z) z ∧ g z=z^n*exp (P z):=by
  let _:=S
  let _:=hS.1
  intro E hE Y h g hh
  have hM:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  let F:=fun x:M=>WithLp.ofLp (x:E3)
  have vanish:=quadratic_curvature_decay_on_an_unmarked_original_surface_makes_the_physical_gaussian_curvature_tend_to_zero_in_every_genuine_puncture_coordinate s hs normal hS quad E hE
  obtain ⟨target0,_,_,_,_⟩:=raw_annular_horizontal_chart_data hM normal hS E hE
  have vert:paperChartDirectionalHeight N E.coord e3 =ᶠ[𝓝[≠](0:ℂ)] fun z=>immersionComplexCoefficient Y z 2:=by
    filter_upwards [target0] with z hz
    have eq:=paper_chart_directional_height_actual hM hS normal.continuous normal.unit E.coord hE z hz e3
    simpa [e3,coordinateToEuclidean,Fin.sum_univ_three,Y,F] using eq
  have en:e3≠0:=fun h=>by have eq:=congrArg (fun v:E3=>v 2) h;norm_num [e3,coordinateToEuclidean] at eq
  obtain ⟨d,dn,ord⟩:=every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts hM normal hS E hE e3 en (hh.congr vert.symm)
  have oh:meromorphicOrderAt h 0=(d:WithTop ℤ):=(meromorphicOrderAt_congr vert).symm.trans (ord E hE).2.1
  have mg:MeromorphicAt (logDeriv g) 0:=any_meromorphic_physical_height_and_bounded_curvature_on_one_gauss_latitude_force_the_actual_logarithmic_gauss_differential_to_extend_meromorphically hM normal hS E hE hh 0
    ⟨1,zero_le_one,(vanish.eventually (Iio_mem_nhds zero_lt_one)).mono (fun _ x _=>x.le)⟩
  have essential:¬MeromorphicAt g 0:=the_weierstrass_gauss_quotient_of_every_unmarked_original_filled_minimal_punctured_torus_is_essential hM normal hS E hE
  have never:∀ᶠ z in 𝓝[≠](0:ℂ),h z≠0:=(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [oh];exact WithTop.coe_ne_top)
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
  have regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z := by
    filter_upwards [target] with z hz
    exact ⟨(rs z hz).1.differentiableAt (by norm_num),(he z hz).2.1⟩
  have rg:∀ᶠ z in 𝓝[≠] (0:ℂ),∀ᶠ w in 𝓝 z,DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧ immersionComplexCoefficient Y w 2≠0:=by
    have e:=eventually_eventually_nhdsWithin.mpr (regular.and never)
    filter_upwards [e,self_mem_nhdsWithin] with z h nz
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nz,and_assoc] using h
  have gu:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ g z ∧ g z≠0:=by
    filter_upwards [target,never] with z hz non
    have q:=he z hz
    exact ⟨nullGauss_analyticAt_of_height (fun j=>scalarComplexCoefficient_analyticAt (q.1 j))
      (immersionComplexCoefficient_null q.2.1) non,nullGauss_ne_zero_of_height (immersionComplexCoefficient_null q.2.1) non⟩
  obtain ⟨n,D,P,Dn,mP,oP,og,factor⟩:=an_essential_punctured_holomorphic_unit_with_meromorphic_logarithmic_differential_has_a_polar_exponential_factor_and_a_logarithmic_pole_of_order_at_least_two gu essential mg
  refine ⟨d,D,n,P,?_,Dn,oh,mg,og,mP,oP,factor⟩
  by_contra! bad
  let Q:=logDeriv g/h
  have qord:meromorphicOrderAt Q 0≤0:=by
    rw [show Q=logDeriv g/h from rfl,meromorphicOrderAt_div mg hh,og,oh]
    norm_cast
    omega
  obtain ⟨c,cp,lower⟩:=nonpositive_meromorphic_order_bounds_the_norm_away_from_zero (mg.div hh) qord
  have exactLat:=every_strict_signed_normal_latitude_occurs_exactly_in_every_unmarked_filled_end hM normal hS E hE e3
    (by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num) 0 (by constructor <;> norm_num)
  let b:=(c/2)^2
  have bp:0<b:=sq_pos_of_pos (half_pos cp)
  obtain ⟨z,lat,hz,reg,⟨ag,gn⟩,low,small⟩:=(exactLat.and_eventually
    ((show ∀ᶠ z in 𝓝[≠](0:ℂ), z∈E.coord.target from target).and (rg.and (gu.and (lower.and (vanish.eventually (Iio_mem_nhds bp))))))).exists
  have sh:=minimal_gaussian_bound_implies_shape_bound rs hz (area hz) bp.le small.le 1
  let v:=N (E.coord.symm z:E3)
  have zero:v 2=0:=(inner_e3 _).symm.trans ((real_inner_comm e3 v).trans lat)
  have off:v≠e3:=by intro e;rw [e] at zero;norm_num [e3,coordinateToEuclidean] at zero
  have eq:stereoGauss v=g z:=(paper_maximal_chart_weierstrass hM hS normal.continuous normal.unit E.coord hE z hz).2
  have sq:=stereoGauss_norm_sq (normal.unit _ (E.coord.symm z).property) off
  change ‖stereoGauss v‖^2=(1+v 2)/(1-v 2) at sq
  rw [eq,zero] at sq
  have mag:‖g z‖=1:=by
    have eq1:‖g z‖^2=(1:ℝ)^2:=by simpa only [add_zero,sub_zero,div_one,one_pow] using sq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp eq1
  have upper:=arbitrary_shape_controls_log_derivative reg ag gn sh
  change 4*‖logDeriv g z‖≤Real.sqrt b*‖h z‖*(Real.exp (Real.log ‖g z‖)+Real.exp (-Real.log ‖g z‖))^2 at upper
  rw [mag,Real.log_one,neg_zero,Real.exp_zero,show Real.sqrt b=c/2 from Real.sqrt_sq (half_pos cp).le] at upper
  have pos:=norm_pos_iff.mpr reg.self_of_nhds.2.2
  change 0<‖h z‖ at pos
  change c≤‖logDeriv g z/h z‖ at low
  rw [norm_div] at low
  have lo:=(le_div_iff₀ pos).mp low
  nlinarith only [lo,upper,mul_pos cp pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_quadratically_curved_unmarked_filled_original_end_with_any_meromorphic_height_has_a_polar_exponential_gauss_map_and_strictly_ordered_actual_poles
