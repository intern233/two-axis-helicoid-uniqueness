import TwoAxisHelicoid.PaperTheGenuineAngularVelocitiesOnTrueShallowPhysicalMinimalLogarithmicSheetsHaveAQuantitativeUniformContinuityModulusOnEverySmallerDiskFromTheirTwoSidedHeightDerivativeBudgetAlone
import TwoAxisHelicoid.PaperEventuallyLocallyBoundedTrueAngularObservablesWithAUniformLocalOscillationModulusHaveAContinuousLocallyUniformLimitOnTheSamePhysicalUltrafilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
def normalizedMaterialAngularVelocity (h:ℂ→ℝ)(w:ℂ)(a:ℝ)(z:ℂ):ℝ:=fderiv ℝ h (w+z) I/a
theorem any_locally_bounded_normalization_of_true_angular_velocities_on_recentered_shallow_minimal_sheets_has_a_continuous_locally_uniform_limit_without_higher_jet_assumptions
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(pos:∀i,0<a i):
    let F:=fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)
    (∀x:ℂ,∃r M:ℝ,0<r ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball x r,
      ContDiffAt ℝ 2 (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧
      sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4 ∧ |F i z|≤M) →
    ∃f:ℂ→ℝ,Continuous f ∧ TendstoLocallyUniformlyOn F f (l:Filter ℕ) univ:=by
  intro F localBound
  apply locally_bounded_real_observables_with_an_eventual_uniform_oscillation_modulus_have_an_actual_continuous_locally_uniform_limit_on_the_prescribed_ultrafilter l F
  · intro x
    obtain ⟨r,M,rp,field⟩:=localBound x
    exact ⟨M,field.mono (fun _ fi=>(fi x (mem_ball_self rp)).2.2.2)⟩
  · intro x η ep
    obtain ⟨r,M,rp,field⟩:=localBound x
    let θ:=angularVelocityOscillationFactor
    have osc:=actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval
    have vanish:Tendsto (fun k:ℕ=>θ^k*(2*M)) atTop (𝓝 0):=by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one osc.1.le osc.2).mul_const (2*M)
    obtain ⟨k,small⟩:=(vanish.eventually_lt_const ep).exists
    let d:=r/4^k
    have dp:0<d:=by dsimp only [d];positivity
    refine ⟨d,dp,?_⟩
    filter_upwards [field] with i fi y hy
    let v:=w i
    have pull{q:ℂ}{t:ℝ}(mem:q∈ball (v+x) t):q-v∈ball x t:=by
      rw [mem_ball,dist_eq_norm] at mem ⊢
      rwa [show q-v-x=q-(v+x) by abel]
    have translation{z:ℂ}{t:ℝ}(mem:z∈ball x t):v+z∈ball (v+x) t:=by simpa only [mem_ball,dist_add_left] using mem
    have scale(z:ℂ)(hz:z∈ball x r):|fderiv ℝ (h i) (v+z) I|≤M*(a i):=by
      have bd:= (fi _ hz).2.2.2
      change |fderiv ℝ (h i) (v+z) I/a i|≤M at bd
      rw [abs_div,abs_of_pos (pos i)] at bd
      exact (div_le_iff₀ (pos i)).mp bd
    have geom(q:ℂ)(hq:q∈ball (v+x) r):ContDiffAt ℝ 2 (h i) q ∧ coordinateMeanCurvature (logarithmicGraph (h i)) q=0 ∧ sublinearSepGradSq (h i) q≤Real.exp (2*q.re)/4:=by
      have fs:=fi (q-v) (pull hq)
      have eq:v+(q-v)=q:=by abel
      change ContDiffAt ℝ 2 (h i) (v+(q-v)) ∧ _ at fs
      rw [eq] at fs
      exact ⟨fs.1,fs.2.1,fs.2.2.1⟩
    have budget(q:ℂ)(hq:q∈ball (v+x) r):fderiv ℝ (h i) q ((1:ℝ) • I)∈Icc (-(M*a i)) (M*a i):=by
      have b:=abs_le.mp (scale _ (pull hq))
      simpa only [show v+(q-v)=q by abel,one_smul,Set.mem_Icc] using b
    have bd:=the_actual_angular_velocity_oscillates_by_at_most_a_universal_geometric_factor_to_the_nth_power_on_each_four_to_the_minus_n_subdisk_of_a_true_shallow_physical_sheet (h i) (v+x) rp 1 (by norm_num) geom budget k (translation hy) (mem_ball_self dp)
    simp only [one_smul] at bd
    change dist (fderiv ℝ (h i) (v+y) I/a i) (fderiv ℝ (h i) (v+x) I/a i)≤η
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (pos i)]
    apply le_trans ((div_le_iff₀ (pos i)).mpr (bd.trans_eq (by ring))) small.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_locally_bounded_normalization_of_true_angular_velocities_on_recentered_shallow_minimal_sheets_has_a_continuous_locally_uniform_limit_without_higher_jet_assumptions
