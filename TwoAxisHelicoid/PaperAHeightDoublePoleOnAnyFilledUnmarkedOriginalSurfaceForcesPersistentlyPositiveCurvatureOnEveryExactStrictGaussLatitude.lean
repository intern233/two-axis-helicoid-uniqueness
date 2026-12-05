import TwoAxisHelicoid.PaperEveryStrictNormalLatitudeIsRealizedExactlyAndFailureOfTheLogarithmicDoublePoleForcesCurvatureBlowupOnEach
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Two coefficients of equal finite meromorphic order have comparable
absolute values throughout a deleted neighborhood. -/
theorem equal_finite_meromorphic_orders_bound_one_coefficient_below_by_a_positive_multiple_of_the_other
    {h G:ℂ→ℂ}(hm:MeromorphicAt h 0)(gm:MeromorphicAt G 0){d:ℤ}
    (ho:meromorphicOrderAt h 0=(d:WithTop ℤ))(go:meromorphicOrderAt G 0=(d:WithTop ℤ)):
    ∃c>0,∀ᶠ z in 𝓝[≠] (0:ℂ),c*‖h z‖≤‖G z‖:=by
  obtain ⟨u,au,_,hu⟩:=(meromorphicOrderAt_eq_int_iff hm).mp ho
  obtain ⟨v,av,nv,gv⟩:=(meromorphicOrderAt_eq_int_iff gm).mp go
  let b:=‖v 0‖/2
  let k:=‖u 0‖+1
  have bp:0<b:=half_pos (norm_pos_iff.mpr nv)
  have kp:0<k:=by dsimp only [k];positivity
  refine ⟨b/k,div_pos bp kp,?_⟩
  have us:∀ᶠ z in 𝓝[≠] (0:ℂ),‖u z‖<k:=(au.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds
  have vs:∀ᶠ z in 𝓝[≠] (0:ℂ),b<‖v z‖:=(av.continuousAt.norm.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.mpr nv))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hu,gv,us,vs] with z eq₁ eq₂ small large
  rw [eq₁,eq₂,smul_eq_mul,smul_eq_mul,norm_mul,norm_mul]
  have cmp:b/k*‖u z‖≤‖v z‖:=(mul_le_mul_of_nonneg_left small.le (div_nonneg bp.le kp.le)).trans (by rw [div_mul_cancel₀ b kp.ne'];exact large.le)
  calc
    _=‖(z-0)^d‖*(b/k*‖u z‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left cmp (norm_nonneg _)

/-- The curvature can stay positive on an exact Gauss latitude even far
out on the end. This conclusion applies to every prescribed normal and
every induced puncture chart with the indicated height pole. -/
theorem a_true_height_double_pole_on_any_unmarked_original_filled_end_forces_a_positive_curvature_lower_bound_at_cofinal_points_of_each_prescribed_gauss_latitude
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
    ∀ν∈Ioo (-1:ℝ) 1,∃b>0,∃ᶠ z in 𝓝[≠] (0:ℂ),(N (E.coord.symm z:E3)) 2=ν ∧ b< |chartGaussianCurvature Y z|:=by
  let _:=S
  let _:=hS.1
  intro E hE Y hh ho ν hv
  by_cases good:MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ)
  case neg => exact ⟨1,zero_lt_one,failure_of_the_logarithmic_double_pole_forces_unbounded_physical_curvature_on_each_actual_latitude raw normal hS E hE hh ho good ν hv 1⟩
  obtain ⟨d,dp,compare⟩:=equal_finite_meromorphic_orders_bound_one_coefficient_below_by_a_positive_multiple_of_the_other hh good.1 ho good.2
  let F:=fun x:M=>WithLp.ofLp (x:E3)
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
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
  let A:=Real.sqrt ((1+ν)/(1-ν))
  have den:0<1-ν:=sub_pos.mpr hv.2
  have num:0<1+ν:=by linarith only [hv.1]
  have ap:0<A:=Real.sqrt_pos.mpr (div_pos num den)
  let T:=(A+A⁻¹)^2
  have tp:0<T:=by dsimp only [T];positivity
  let b:=(d/T)^2
  have bp:0<b:=sq_pos_of_pos (div_pos dp tp)
  have rg:∀ᶠ z in 𝓝[≠] (0:ℂ),∀ᶠ w in 𝓝 z,DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧ immersionComplexCoefficient Y w 2≠0:=by
    have e:=eventually_eventually_nhdsWithin.mpr (regular.and never)
    filter_upwards [e,self_mem_nhdsWithin] with z h nz
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nz,and_assoc] using h
  have exactLat:=every_strict_signed_normal_latitude_occurs_exactly_in_every_unmarked_filled_end raw normal hS E hE e3 (by apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;rw [e3,norm_coord_sq];norm_num) ν hv
  refine ⟨b,bp,?_⟩
  apply (exactLat.and_eventually ((show ∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target from target).and (compare.and rg))).mono
  rintro z ⟨lat,hz,lower,reg⟩
  have north:(N (E.coord.symm z:E3)) 2=ν:=by
    calc
      _=inner ℝ (N (E.coord.symm z:E3)) e3 := (inner_e3 _).symm
      _=inner ℝ e3 (N (E.coord.symm z:E3)) := real_inner_comm _ _
      _=ν:=lat
  refine ⟨north,?_⟩
  by_contra! bad
  have sh:=minimal_gaussian_bound_implies_shape_bound rs hz (area hz) bp.le bad 1
  have ga:=he z hz
  have nz:=reg.self_of_nhds.2.2
  have ag:=nullGauss_analyticAt_of_height (fun j=>scalarComplexCoefficient_analyticAt (ga.1 j)) (immersionComplexCoefficient_null ga.2.1) nz
  have nn:=nullGauss_ne_zero_of_height (immersionComplexCoefficient_null ga.2.1) nz
  have est:=arbitrary_shape_controls_log_derivative reg ag nn sh
  let v:=N (E.coord.symm z:E3)
  have eq:stereoGauss v=immersionGaussMap Y z:=(paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit E.coord hE z hz).2
  have off:v≠e3:=by
    intro wrong
    have nv:v 2=ν:=north
    rw [wrong] at nv
    have el:e3 2=1:=by simp [e3]
    linarith only [el,nv,hv.2]
  have sq:=stereoGauss_norm_sq (normal.unit _ (E.coord.symm z).property) off
  have mag:‖immersionGaussMap Y z‖=A:=by
    change ‖stereoGauss v‖^2=(1+v 2)/(1-v 2) at sq
    rw [eq,show v 2=ν from north] at sq
    have rt:A^2=(1+ν)/(1-ν):=Real.sq_sqrt (div_pos num den).le
    nlinarith only [rt,sq,norm_nonneg (immersionGaussMap Y z),ap]
  rw [mag,Real.exp_log ap,Real.exp_neg,Real.exp_log ap,show Real.sqrt b=d/T from Real.sqrt_sq (div_nonneg dp.le tp.le)] at est
  change 4*‖immersionGaussLogDerivative Y z‖≤d/T*‖immersionComplexCoefficient Y z 2‖*T at est
  have upper:4*‖immersionGaussLogDerivative Y z‖≤d*‖immersionComplexCoefficient Y z 2‖:=est.trans_eq (by field_simp [tp.ne'])
  nlinarith only [upper,lower,mul_pos dp (norm_pos_iff.mpr nz)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_height_double_pole_on_any_unmarked_original_filled_end_forces_a_positive_curvature_lower_bound_at_cofinal_points_of_each_prescribed_gauss_latitude
