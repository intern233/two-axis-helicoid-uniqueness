import TwoAxisHelicoid.PaperUniformMixedHeightVelocity
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper

open Set Filter Topology Metric Complex

private theorem mixedVelocity_near_profile (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), ∀ z : ℂ,
      dist z ⟨k*t,t⟩ < δ →
        dist (associateLogVelocity k z) (associateLogVelocity k ⟨k*t,t⟩) < ε := by
  let profile (t : ℝ) : ℂ := ⟨k*t,t⟩
  have cp : Continuous profile := by
    have eq : profile = fun t : ℝ => (k:ℂ)*t+(t:ℂ)*I := by
      funext t
      apply Complex.ext <;> simp [profile]
    rw [eq]
    fun_prop
  have cV : Continuous (associateLogVelocity k) := by unfold associateLogVelocity; fun_prop
  have compact := (isCompact_Icc (a := -(2*Real.pi)) (b := 2*Real.pi)).image cp
  obtain ⟨δ,dp,control⟩ := Metric.mem_uniformity_dist.mp
    (compact.uniformContinuousAt_of_continuousAt _ (fun _ _ => cV.continuousAt)
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ,dp,?_⟩
  intro t ht z near
  have h := @control (profile t) z (dist_comm z (profile t) ▸ near)
  exact dist_comm (associateLogVelocity k (profile t)) (associateLogVelocity k z) ▸
    h (mem_image_of_mem profile ht)

/-- On an actual embedded level in height coordinates, a Gauss logarithm
normalized to zero at the center has a definite derivative discrepancy from
every fixed mixed linear profile somewhere on the finite track. -/
theorem embedded_height_level_gauss_jet_gap (k : ℝ) (hk : k ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ {U : Set ℂ} (X : ℂ → Fin 3 → ℝ)
      (w : ℂ) (a : ℝ), a ≠ 0 → InjOn X U → (∀ z ∈ U, X z 2 = z.re) →
      MapsTo (associateHeightTrack w a) (Icc (-(2 * Real.pi)) (2 * Real.pi)) U →
      ∀ L J : ℝ → ℂ, L 0 = 0 →
      (∀ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), HasDerivAt L (J t) t ∧
        HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (L t)) 1))
          (associateHeightTrack w a t)) →
      ∃ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), η ≤ ‖J t - ⟨k,1⟩‖ := by
  obtain ⟨ε,ep,sep⟩ := embedded_height_level_velocity_gap k hk
  obtain ⟨δ,dp,control⟩ := mixedVelocity_near_profile k ep
  let T := 2 * Real.pi
  have tp : 0 < T := by dsimp [T]; positivity
  let η := δ / (T + 1)
  have hp : 0 < η := div_pos dp (by positivity)
  refine ⟨η,hp,?_⟩
  intro U X w a ha inj height maps L J center data
  by_contra! small
  obtain ⟨t,ht,gap⟩ := sep X w a ha inj height maps L (fun t ht => (data t ht).2)
  apply gap.not_gt (control t ht (L t) ?_)
  let P := fun t : ℝ => t • (⟨k,1⟩ : ℂ)
  have eq (t : ℝ) : P t = ⟨k*t,t⟩ := by
    apply Complex.ext <;> simp [P,mul_comm]
  have zero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, tp.le⟩
  have len : |t| ≤ T := abs_le.mpr ht
  have mv := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => L x - P x) (f' := fun x => J x - ⟨k,1⟩)
    (fun x hx => ((data x hx).1.sub (by simpa [P] using
      ((hasDerivAt_id x).smul_const (⟨k,1⟩ : ℂ)))).hasDerivWithinAt)
    (fun x hx => (small x hx).le) zero ht
  have upper : dist (L t) (P t) ≤ η * T := by
    rw [dist_eq_norm]
    exact le_trans (by simpa only [P,zero_smul,center,sub_zero,sub_self,Real.norm_eq_abs] using mv)
      (mul_le_mul_of_nonneg_left len hp.le)
  rw [← eq t]
  refine upper.trans_lt ?_
  calc
    η * T < η * (T+1) := mul_lt_mul_of_pos_left (lt_add_one _) hp
    _ = δ := div_mul_cancel₀ δ (by positivity)

/-- In complex height coordinates at a center with Gauss value one, the
holomorphic logarithm has a genuine complex derivative. Somewhere on a
fixed number of turns its scaled derivative differs from the prescribed
mixed slope by a uniform amount depending only on the slope. -/
theorem actual_holomorphic_height_log_derivative_gap (k : ℝ) (hk : k ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ {U : Set ℂ} (X : ℂ → Fin 3 → ℝ) (G : ℂ → ℂ)
      (w : ℂ) (a : ℝ), a ≠ 0 → InjOn X U → (∀ z ∈ U, X z 2 = z.re) →
      MapsTo (associateHeightTrack w a) (Icc (-(2 * Real.pi)) (2 * Real.pi)) U →
      exp (G w) = 1 →
      (∀ z ∈ U, DifferentiableAt ℂ G z ∧
        HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z) →
      ∃ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi),
        η ≤ ‖(a⁻¹ • I) * deriv G (associateHeightTrack w a t) - ⟨k,1⟩‖ := by
  obtain ⟨η,pos,gap⟩ := embedded_height_level_gauss_jet_gap k hk
  refine ⟨η,pos,?_⟩
  intro U X G w a ha inj height maps phase data
  let path := associateHeightTrack w a
  let L := fun t : ℝ => G (path t) - G w
  have atCenter : L 0 = 0 := by simp [L,path,associateHeightTrack]
  apply gap X w a ha inj height maps L _ atCenter
  intro t ht
  obtain ⟨hol,form⟩ := data _ (maps ht)
  have actual : exp (L t) = exp (G (path t)) := by simp [L,exp_sub,phase]
  refine ⟨?_,by rw [actual]; exact form⟩
  exact (hol.hasDerivAt.scomp t (associateHeightTrack_deriv w a t)).sub_const _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_height_level_gauss_jet_gap
#print axioms TwoAxisHelicoid.Paper.actual_holomorphic_height_log_derivative_gap
