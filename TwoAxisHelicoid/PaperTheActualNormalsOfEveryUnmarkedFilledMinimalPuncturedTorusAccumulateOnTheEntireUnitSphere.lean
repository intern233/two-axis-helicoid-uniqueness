import TwoAxisHelicoid.PaperTheActualWeierstrassGaussQuotientOfEveryUnmarkedFilledMinimalPuncturedTorusIsEssential
import TwoAxisHelicoid.PaperEveryProperRotationCarriesThePrescribedPhysicalUnitNormalAndOriginalFilledCoordinateExactly
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- A missing north-polar cap uniformly bounds the actual finite Gauss
coefficient and gives it a removable puncture, contradicting essentiality. -/
theorem the_true_north_normal_is_approached_on_each_unmarked_filled_end
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ c:ℝ, c<1 → ∃ᶠ z in 𝓝[≠] (0:ℂ), c<(N (E.coord.symm z:E3)) 2 := by
  let _:=S
  let _:=hS.1
  intro E he c high missing
  let g:=paperChartGauss N E.coord
  let F:=fun z=>N (E.coord.symm z:E3)
  let K:=2/(1-c)
  have den:0<1-c:=sub_pos.mpr high
  have kp:0≤K:=div_nonneg (by norm_num) den.le
  have target:E.coord.target∈𝓝[≠](0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have data:∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ g z ∧ ‖g z‖≤K+1 := by
    filter_upwards [target,missing] with z hz bad
    have low:(F z) 2≤c:=le_of_not_gt bad
    have d:0<1-(F z) 2:=by linarith
    have n:=normal.unit _ (E.coord.symm z).property
    have north:F z≠e3:=by intro h;rw [h] at d;norm_num [e3,coordinateToEuclidean] at d
    have nc:Continuous (fun p:M=>N (p:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
    have cont:ContinuousAt F z:=nc.continuousAt.comp (E.coord.continuousAt_symm hz)
    have co (j:Fin 3):ContinuousAt (fun w=>(F w) j) z:=(_root_.PiLp.continuous_apply 2 _ j).continuousAt.comp cont
    have gc:ContinuousAt g z:=by
      change ContinuousAt (fun w=>((F w 0:ℂ)+I*(F w 1:ℂ))/(1-(F w 2:ℂ))) z
      apply ((Complex.continuous_ofReal.continuousAt.comp (co 0)).add (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (co 1)))).div
        (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp (co 2)))
      change (1:ℂ)-((F z) 2:ℂ)≠0
      intro eq
      have q:=congrArg Complex.re eq
      simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at q
      exact d.ne' q
    have mag:=stereoGauss_norm_sq n north
    change ‖g z‖^2=(1+(F z) 2)/(1-(F z) 2) at mag
    have eq:‖g z‖^2≤K:=by
      rw [mag]
      calc
        _ ≤ 2/(1-(F z) 2) := div_le_div_of_nonneg_right (by linarith) d.le
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) den (by linarith)
    exact ⟨((paper_chart_forms_regular raw hS normal.continuous normal.unit E.coord he z hz).2.1.analyticAt gc).differentiableAt,
      by nlinarith [norm_nonneg (g z),sq_nonneg (‖g z‖-1/2)]⟩
  obtain ⟨r,rp,cap⟩:=Metric.mem_nhdsWithin_iff.mp data
  have localData (z:ℂ) (p:0<‖z‖) (s:‖z‖<r):=cap (show z∈ball 0 r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr s,norm_pos_iff.mp p⟩)
  have mg:MeromorphicAt g 0:=by
    apply meromorphic_of_sparse_circle_norm_bounds rp (fun z p s=>(localData z p s).1) 0 (K+1)
    intro ε ep
    obtain ⟨b,bp,bt⟩:=exists_between (lt_min ep rp)
    refine ⟨b,bp,bt.trans_le (min_le_left _ _),?_⟩
    intro z size
    simpa only [pow_zero,one_mul] using (localData z (size ▸ bp) (size ▸ bt.trans_le (min_le_right _ _))).2
  apply the_weierstrass_gauss_quotient_of_every_unmarked_original_filled_minimal_punctured_torus_is_essential raw normal hS E he
  apply mg.congr
  filter_upwards [target] with z hz
  exact (paper_chart_coefficients_actual raw hS normal.continuous normal.unit E.coord he z hz).2.1.self_of_nhds

/-- In every prescribed unmarked filling, the cluster set of the genuine
physical Gauss map at infinity is the entire unit sphere. -/
theorem every_unit_vector_is_a_cluster_value_of_the_true_normal_on_each_unmarked_filled_end
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ n:E3, ‖n‖=1 → ∀ ε>0, ∃ᶠ z in 𝓝[≠] (0:ℂ), dist (N (E.coord.symm z:E3)) n<ε := by
  let _:=S
  let _:=hS.1
  intro E he n un ε ep
  obtain ⟨R,proper,align⟩:=paper_proper_rotation_with_prescribed_physical_height_axis n un
  obtain ⟨rawP,normalP,T,hT,D,hd,phys⟩:=a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly raw normal hS R proper E he
  let _:=T
  let _:=hT.1
  have side:=the_true_north_normal_is_approached_on_each_unmarked_filled_end rawP normalP hT D hd (1-ε^2/2) (by nlinarith [sq_pos_of_pos ep])
  apply side.mono
  intro z hz
  let F:=N (E.coord.symm z:E3)
  change 1-ε^2/2<(R (N (R.symm (D.coord.symm z:E3)))) 2 at hz
  rw [phys,R.symm_apply_apply] at hz
  have ip:(R F) 2=inner ℝ F n:=by rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
  change 1-ε^2/2<(R F) 2 at hz
  rw [ip] at hz
  change dist F n<ε
  rw [dist_eq_norm]
  have nn:‖F‖=1:=normal.unit _ (E.coord.symm z).property
  have sq:=norm_sub_sq_real F n
  rw [un,nn] at sq
  nlinarith [norm_nonneg (F-n)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_north_normal_is_approached_on_each_unmarked_filled_end
#print axioms TwoAxisHelicoid.Paper.every_unit_vector_is_a_cluster_value_of_the_true_normal_on_each_unmarked_filled_end
