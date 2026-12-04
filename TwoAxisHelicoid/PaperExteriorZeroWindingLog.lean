import TwoAxisHelicoid.PuncturedGaussLogFactorization
import TwoAxisHelicoid.HolomorphicLocalWinding

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric Bornology
open scoped Topology

private theorem exterior_direction_zpow {z : ℂ} (nz : z≠0) (n : ℤ) :
    planeOrientationDirection (z^n)=n • planeOrientationDirection z := by
  have one : planeOrientationDirection 1=0 := by
    have p := planeOrientationDirection_mul (z:=1) (w:=1) one_ne_zero one_ne_zero
    rw [mul_one] at p
    exact add_left_cancel (a:=planeOrientationDirection 1) (p.symm.trans (add_zero _).symm)
  let h : ℂˣ →* Multiplicative OrientationCircle :=
    { toFun := fun x => Multiplicative.ofAdd (planeOrientationDirection (x:ℂ))
      map_one' := one
      map_mul' := fun x y => planeOrientationDirection_mul x.ne_zero y.ne_zero }
  have eq := congrArg Multiplicative.toAdd (map_zpow h (Units.mk0 z nz) n)
  change planeOrientationDirection (((Units.mk0 z nz)^n : ℂˣ):ℂ)=n • planeOrientationDirection z at eq
  simpa only [Units.val_zpow_eq_zpow_val,Units.val_mk0] using eq

private theorem degree_exp_of_continuous {K : OrientationCircle → ℂ} (ck : Continuous K) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (exp (K a))) 0 := by
  let F := fun p : ℝ×OrientationCircle => exp ((p.1:ℂ)*K p.2)
  have c : Continuous F := ((continuous_ofReal.comp continuous_fst).mul (ck.comp continuous_snd)).cexp
  have dir : Continuous (planeOrientationDirection ∘ F) := continuous_iff_continuousAt.mpr fun p =>
    (planeOrientationDirection_continuousAt (show F p≠0 from exp_ne_zero _)).comp c.continuousAt
  have h : HasOrientationCircleDegree (fun a => (planeOrientationDirection ∘ F) (0,a)) 0 := by
    simpa [F] using orientationCircle_degree_const (planeOrientationDirection 1)
  simpa [F] using h.family (t:=1) dir

/-- Vanishing degree on large circles gives a single-valued holomorphic
logarithm throughout a full neighborhood of infinity. -/
theorem exterior_holomorphic_log_of_winding_zero {g : ℂ→ℂ}
    (analytic : ∀ᶠ w : ℂ in cobounded ℂ,AnalyticAt ℂ g w ∧ g w≠0)
    (wind : ∃ B : ℝ,∀ r : ℝ,B≤r →
      HasOrientationCircleDegree (fun a => planeOrientationDirection (g (r • orientationRay a))) 0) :
    ∃ L : ℂ→ℂ,∀ᶠ w : ℂ in cobounded ℂ,AnalyticAt ℂ L w ∧ g w=exp (L w) := by
  let G := fun z : ℂ => g z⁻¹
  have rg : ∀ᶠ z in 𝓝[≠] (0:ℂ),AnalyticAt ℂ G z ∧ G z≠0 := by
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually analytic,self_mem_nhdsWithin] with z gz zn
    exact ⟨gz.1.comp (analyticAt_id.inv zn),gz.2⟩
  obtain ⟨ε,ep,good⟩ := Metric.mem_nhdsWithin_iff.mp rg
  obtain ⟨n,F,factor⟩ := punctured_holomorphic_unit_factor ep (fun z hz sm =>
    good ⟨mem_ball_zero_iff.mpr sm,norm_pos_iff.mp hz⟩)
  obtain ⟨B,winds⟩ := wind
  let r := 1+max B ε⁻¹
  have rp : 0<r := by dsimp [r]; linarith [le_max_right B ε⁻¹,inv_pos.mpr ep]
  have rb : B≤r := by dsimp [r]; linarith [le_max_left B ε⁻¹]
  have small : r⁻¹<ε := by
    apply (inv_lt_comm₀ rp ep).mpr
    dsimp [r]
    linarith [le_max_right B ε⁻¹]
  let z := fun a => r • orientationRay a
  have cz : Continuous z := orientationRay_continuous.const_smul r
  have nz (a : OrientationCircle) : z a≠0 := smul_ne_zero rp.ne' (orientationRay_ne_zero _)
  have normz (a : OrientationCircle) : ‖(z a)⁻¹‖=r⁻¹ := by simp [z,Real.norm_of_nonneg rp.le]
  have f (a : OrientationCircle) := factor (z a)⁻¹ (norm_pos_iff.mpr (inv_ne_zero (nz a))) ((normz a) ▸ small)
  have fc : Continuous (fun a => F (z a)⁻¹) := continuous_iff_continuousAt.mpr fun a =>
    (f a).1.continuousAt.comp (f:=fun b => (z b)⁻¹) (cz.continuousAt.inv₀ (nz a))
  have total := (orientationCircle_degree_id.zsmul (-n)).add (degree_exp_of_continuous fc)
  have view (a : OrientationCircle) :
      planeOrientationDirection (g (z a))=(-n) • a+planeOrientationDirection (exp (F (z a)⁻¹)) := by
    have h := (f a).2
    change g ((z a)⁻¹)⁻¹=_ at h
    rw [inv_inv] at h
    rw [h,inv_zpow,←zpow_neg,planeOrientationDirection_mul (zpow_ne_zero _ (nz a)) (exp_ne_zero _),
      exterior_direction_zpow (nz a),planeOrientationDirection_scaled_ray rp]
  have second : HasOrientationCircleDegree (fun a => planeOrientationDirection (g (z a))) (-n) := by
    simp only [view]
    simpa only [id_eq,mul_one,add_zero] using total
  have no := second.unique (winds r rb)
  have zero : n=0 := by omega
  refine ⟨fun w => F w⁻¹,?_⟩
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ),AnalyticAt ℂ F z ∧ G z=exp (F z) := by
    let V := ball (0:ℂ) ε ∩ {0}ᶜ
    have op : IsOpen V := isOpen_ball.inter isOpen_compl_singleton
    have ds : DifferentiableOn ℂ F V := fun z hz =>
      (factor z (norm_pos_iff.mpr hz.2) (mem_ball_zero_iff.mp hz.1)).1.differentiableAt.differentiableWithinAt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) ep)] with z zn sm
    exact ⟨ds.analyticOnNhd op _ ⟨sm,zn⟩,by simpa only [zero,zpow_zero,one_mul] using
      (factor z (norm_pos_iff.mpr zn) (mem_ball_zero_iff.mp sm)).2⟩
  filter_upwards [tendsto_inv₀_cobounded'.eventually near, eventually_cobounded_le_norm (E:=ℂ) 1] with w h big
  have wn : w≠0 := norm_pos_iff.mp (zero_lt_one.trans_le big)
  exact ⟨h.1.comp (analyticAt_id.inv wn),by simpa only [G,inv_inv] using h.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exterior_holomorphic_log_of_winding_zero
