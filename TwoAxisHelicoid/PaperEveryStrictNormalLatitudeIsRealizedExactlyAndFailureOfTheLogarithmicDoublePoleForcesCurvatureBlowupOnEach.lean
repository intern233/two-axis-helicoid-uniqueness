import TwoAxisHelicoid.PaperTheActualNormalsOfEveryUnmarkedFilledMinimalPuncturedTorusAccumulateOnTheEntireUnitSphere
import TwoAxisHelicoid.PaperOneHighConnectedSectionAndOneBoundedPhysicalNormalLatitudeGiveAllActualEndWeierstrassPoles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology Matrix
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

/-- All strict signed normal latitudes in every unit spatial direction occur
exactly at points tending to the puncture of any unmarked filled end. -/
theorem every_strict_signed_normal_latitude_occurs_exactly_in_every_unmarked_filled_end
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ n:E3, ‖n‖=1 → ∀ c∈Ioo (-1:ℝ) 1, ∃ᶠ z in 𝓝[≠] (0:ℂ), inner ℝ n (N (E.coord.symm z:E3))=c := by
  let _:=S
  intro E he n unit c hc missing
  let F:=fun z=>N (E.coord.symm z:E3)
  let f:=fun z=>inner ℝ n (F z)
  have osc (x y:E3): |inner ℝ n x-inner ℝ n y|≤dist x y := by
    rw [←inner_sub_right,dist_eq_norm]
    simpa only [unit,one_mul] using abs_real_inner_le_norm n (x-y)
  have above:∃ᶠ z in 𝓝[≠] (0:ℂ), c<f z := by
    apply (every_unit_vector_is_a_cluster_value_of_the_true_normal_on_each_unmarked_filled_end raw normal hS E he n unit (1-c) (sub_pos.mpr hc.2)).mono
    intro z h
    have e:=(osc (F z) n).trans_lt h
    rw [real_inner_self_eq_norm_sq,unit,one_pow] at e
    exact (by dsimp [f];linarith [(abs_lt.mp e).1])
  have below:∃ᶠ z in 𝓝[≠] (0:ℂ), f z<c := by
    apply (every_unit_vector_is_a_cluster_value_of_the_true_normal_on_each_unmarked_filled_end raw normal hS E he (-n) (by simpa only [norm_neg] using unit) (1+c) (by linarith [hc.1])).mono
    intro z h
    have e:=(osc (F z) (-n)).trans_lt h
    rw [inner_neg_right,real_inner_self_eq_norm_sq,unit,one_pow] at e
    exact (by dsimp [f];linarith [(abs_lt.mp e).2])
  have target:E.coord.target∈𝓝[≠](0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have good:∀ᶠ z in 𝓝[≠] (0:ℂ), z∈E.coord.target ∧ f z≠c:=inter_mem target missing
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhdsWithin_iff.mp good
  let U:={z:ℂ | 0<‖z‖ ∧ ‖z‖<r}
  have germ:∀ᶠ z in 𝓝[≠] (0:ℂ), z∈U := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z n b
    exact ⟨norm_pos_iff.mpr n,mem_ball_zero_iff.mp b⟩
  have all (z:ℂ) (h:z∈U) := inside (show z∈ball 0 r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr h.2,norm_pos_iff.mp h.1⟩)
  have nc:Continuous (fun p:M=>N (p:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  have cf:ContinuousOn f U:=continuousOn_const.inner ((nc.comp_continuousOn E.coord.continuousOn_symm).mono fun z h=>(all z h).1)
  obtain ⟨z₁,low,p₁⟩:=(below.and_eventually germ).exists
  obtain ⟨z₂,high,p₂⟩:=(above.and_eventually germ).exists
  obtain ⟨z,mem,eq⟩:=(complex_open_annulus_isPreconnected (r:=0) (R:=r) le_rfl).intermediate_value p₁ p₂ cf ⟨low.le,high.le⟩
  exact (all z mem).2 eq

/-- If the height already has its double pole but the logarithmic Gauss form
fails its double-pole conclusion, physical Gaussian curvature is unbounded on
each prescribed strict latitude at points arbitrarily close to the puncture. -/
theorem failure_of_the_logarithmic_double_pole_forces_unbounded_physical_curvature_on_each_actual_latitude
    {M : Set E3} (raw : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E₀ : PuncturedComplexEnd M), E₀.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E₀.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
    ¬ (MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧ meromorphicOrderAt (immersionGaussLogDerivative Y) 0=((-2:ℤ):WithTop ℤ)) →
    ∀ ν∈Ioo (-1:ℝ) 1, ∀ B:ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), (N (E₀.coord.symm z:E3)) 2=ν ∧ B < |chartGaussianCurvature Y z| := by
  let _:=S
  let _:=hS.1
  intro E₀ hE₀ Y hm ho fail ν hv B missing
  apply fail
  have curvature : ∃ C:ℝ, 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), (N (E₀.coord.symm z:E3)) 2=ν → |chartGaussianCurvature Y z|≤C := by
    refine ⟨max 0 B,le_max_left _ _,?_⟩
    filter_upwards [missing] with z no
    exact fun h=> (le_of_not_gt (fun b=>no ⟨h,b⟩)).trans (le_max_right _ _)
  obtain ⟨C,cp,bound⟩ := curvature
  let A := Real.sqrt ((1+ν)/(1-ν))
  have den : 0<1-ν := sub_pos.mpr hv.2
  have num : 0<1+ν := by linarith [hv.1]
  have ap : 0<A := Real.sqrt_pos.mpr (div_pos num den)
  apply bounded_gaussian_curvature_on_one_prescribed_actual_gauss_latitude_forces_the_logarithmic_double_pole raw normal hS E₀ hE₀ hm ho (Real.log A)
  refine ⟨C,cp,?_⟩
  obtain ⟨target,_,_,null,_⟩ := raw_annular_horizontal_chart_data raw normal hS E₀ hE₀
  have never := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp (show meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0≠⊤ by rw [ho]; norm_num)
  filter_upwards [target,never,null,bound] with z hz non nn bd
  intro level
  apply bd
  let n := N (E₀.coord.symm z:E3)
  have eq : stereoGauss n=immersionGaussMap Y z :=
    (paper_maximal_chart_weierstrass raw hS normal.continuous normal.unit E₀.coord hE₀ z hz).2
  have nz : stereoGauss n≠0 := eq ▸ nullGauss_ne_zero_of_height nn non
  have np : n≠e3 := by intro e; apply nz; simp [e,stereoGauss,e3]
  have ns : ‖stereoGauss n‖=A := Real.log_injOn_pos (norm_pos_iff.mpr nz) ap (by simpa only [eq] using level)
  have sq := stereoGauss_norm_sq (normal.unit _ (E₀.coord.symm z).2) np
  have neq : 1-n 2≠0 := sub_ne_zero.mpr (fun e => np ((unit_normal_north_iff (normal.unit _ (E₀.coord.symm z).2)).mp e.symm))
  have vv : A^2=(1+ν)/(1-ν) := Real.sq_sqrt (div_pos num den).le
  rw [ns,vv] at sq
  have a := (div_eq_div_iff den.ne' neq).mp sq
  change n 2=ν
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_strict_signed_normal_latitude_occurs_exactly_in_every_unmarked_filled_end
#print axioms TwoAxisHelicoid.Paper.failure_of_the_logarithmic_double_pole_forces_unbounded_physical_curvature_on_each_actual_latitude
