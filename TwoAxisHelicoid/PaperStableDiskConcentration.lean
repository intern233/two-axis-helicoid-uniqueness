import TwoAxisHelicoid.PaperComplexSmallEnergyTest
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex MeasureTheory Topology Metric
open scoped Topology ContDiff

/-- Stability on the unit disk prevents a nonnegative potential of size b/a² from
persisting on a disk with radius θa as a tends to zero. The lower bound is uniform
over all such potentials. -/
theorem stable_disk_concentration_bounds_scale_below {b θ:ℝ} (bp:0<b) (tp:0<θ):
    ∃ ε:ℝ,0<ε ∧ ∀ (a:ℝ) (V:ℂ→ℝ),0<a→ ContinuousOn V (ball (0:ℂ) 1)→
    (∀ z∈ball (0:ℂ) 1,0≤V z)→(∀ z∈ball (0:ℂ) (θ*a),b/a^2≤V z)→
    (∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆ball (0:ℂ) 1→
      0≤∫ z,planeGradientSq v z-V z*(v z)^2)→ε≤a := by
  let d:=min θ 1
  have dp:0<d:=lt_min tp zero_lt_one
  obtain ⟨f,sf,cf,one,energy⟩:=exists_complex_smooth_cutoff_small_energy
    (show 0<b*Real.pi*d^2 by positivity)
  obtain ⟨M,mp,bounded⟩:=cf.isBounded.exists_pos_norm_le
  refine ⟨1/(M+1),by positivity,?_⟩
  intro a V ap cv nn low stable
  by_contra! small
  have aM:a*(M+1)<1:=(lt_div_iff₀ (by positivity : 0<M+1)).mp small
  let T:ℂ≃ₜℂ:=Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ap.ne')
  let g:=f ∘ T
  have sg:ContDiff ℝ ∞ g:=sf.comp (a⁻¹ • ContinuousLinearMap.id ℝ ℂ).contDiff
  have cg:HasCompactSupport g:=cf.comp_homeomorph T
  have supp:tsupport g⊆ball (0:ℂ) 1:=by
    intro z hz
    rw [tsupport_comp_eq_preimage f T] at hz
    have h:=bounded (T z) hz
    change ‖a⁻¹ • z‖≤M at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),←div_eq_inv_mul] at h
    rw [mem_ball_zero_iff]
    nlinarith [(div_le_iff₀ ap).mp h]
  let B:=ball (0:ℂ) (d*a)
  have oneB(z:ℂ)(hz:z∈B):g z=1:=by
    apply one
    change ‖a⁻¹ • z‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),←div_eq_inv_mul,div_le_one ap]
    exact (mem_ball_zero_iff.mp hz).le.trans (by simpa using mul_le_mul_of_nonneg_right (min_le_right θ 1) ap.le)
  have nnAll(z:ℂ):0≤V z*(g z)^2:=by
    by_cases H:z∈tsupport g
    · exact mul_nonneg (nn z (supp H)) (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport H]
  have pot:Integrable (fun z=>V z*(g z)^2):=by
    have c:Continuous (fun z=>V z*(g z)^2):=continuous_iff_continuousAt.mpr fun z=>by
      by_cases H:z∈tsupport g
      · exact ((cv.continuousAt (isOpen_ball.mem_nhds (supp H))).mul (sg.continuous.continuousAt.pow 2))
      · exact (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq (mem_of_superset ((isClosed_tsupport g).isOpen_compl.mem_nhds H) (fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw]))
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro cg (fun z hz=>by simp [image_eq_zero_of_notMem_tsupport hz]))
  have grad:Integrable (planeGradientSq g):=by
    have part(w:ℂ):Continuous (planePartial w g):=(sg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((part 1).pow 2).add ((part I).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro cg (fun z hz=>by simp [planePartial,fderiv_of_notMem_tsupport ℝ hz]))
  have vol:volume.real B=(d*a)^2*Real.pi:=by
    simp [B,Measure.real_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg dp.le ap.le)]
  have lower:b*Real.pi*d^2≤∫ z,V z*(g z)^2:=calc
    _ = ∫ _z in B,b/a^2 := by rw [setIntegral_const,smul_eq_mul,vol];field_simp
    _ ≤ ∫ z in B,V z*(g z)^2 :=by
      apply setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne)) pot.integrableOn isOpen_ball.measurableSet
      intro z hz
      rw [oneB z hz,one_pow,mul_one]
      exact low z (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left θ 1) ap.le) hz)
    _ ≤ _ := setIntegral_le_integral pot (.of_forall nnAll)
  have st:=stable g sg cg supp
  rw [integral_sub grad pot] at st
  have invariant:(∫ z,planeGradientSq g z)=∫ z,planeGradientSq f z:=
    plane_dirichlet_integral_invariant_under_positive_dilation sf (inv_pos.mpr ap)
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.stable_disk_concentration_bounds_scale_below
