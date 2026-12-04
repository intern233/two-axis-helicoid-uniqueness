import TwoAxisHelicoid.PaperStableDiskConcentration
import TwoAxisHelicoid.PaperUnivalentScaleDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex MeasureTheory Topology Metric
open scoped Topology ContDiff

/-- At a point of genuine curvature the Jacobi density in a fixed disk has a
positive lower bound m and the invariant radial-weighted density has lower
bound b. No sufficiently wide stable finite collar can accommodate such a
chart at uniformly bounded intrinsic radial distance. -/
theorem no_wide_stable_collar_at_positive_density {r m b:ℝ} (rp:0 < r) (mp:0 < m) (bp:0 < b) (D₀:ℝ):

    ∃ R:ℝ,0 < R ∧ D₀ < R ∧ ∀ (f:ℂ→ℂ) (J W D:ℂ→ℝ),
      AnalyticOnNhd ℂ f (ball 0 r) → InjOn f (ball 0 r) → f 0=0 →
      MapsTo f (ball 0 r) (ball 0 1) →
      ContinuousOn J (ball 0 1) → (∀ z∈ball (0:ℂ) 1,0≤J z) →
      ContinuousOn W (ball 0 1) →
      (∀ z∈ball (0:ℂ) r,m≤J (f z)*‖deriv f z‖^2 ∧ b≤W (f z) ∧ D (f z)≤D₀) →
      (∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆ball (0:ℂ) 1→
        0≤∫ z,planeGradientSq v z-J z*(v z)^2) →
      (∀ K:Set ℂ,IsCompact K→K⊆ball (0:ℂ) 1→(∀ z∈K,D z≤R)→
        (∫ z in K,W z)≤volume.real (ball (0:ℂ) 1)*(8/R^2)) → False := by
  obtain ⟨s,C,sp,sr,cp,distort⟩:=univalent_inner_disk_at_derivative_scale rp
  let θ:=s/2
  have tp:0 < θ:=half_pos sp
  obtain ⟨ε,ep,scale⟩:=stable_disk_concentration_bounds_scale_below (by positivity : 0 < m/C^2) tp
  let K:=closedBall (0:ℂ) (θ*ε)
  have comp:IsCompact K:=isCompact_closedBall _ _
  have vol:0 < volume.real K:=by
    have H:volume.real K=(θ*ε)^2*Real.pi:=by
      simp [K,Measure.real_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg tp.le ep.le)]
    rw [H];positivity
  let A:=volume.real (ball (0:ℂ) 1)*8
  obtain ⟨R,hr⟩:=exists_gt (max (max D₀ 1) (A/(volume.real K*b)))
  have big:1<R:=(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hr)
  have Rpos:0 < R:=zero_lt_one.trans big
  have Dlt:D₀ < R:=(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hr)
  have small:volume.real (ball (0:ℂ) 1)*(8/R^2)<volume.real K*b:=by
    rw [←mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos Rpos)]
    have lt:=(div_lt_iff₀ (mul_pos vol bp)).mp ((le_max_right _ _).trans_lt hr)
    have sq:=mul_le_mul_of_nonneg_left big.le Rpos.le
    dsimp only [A] at lt
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg vol.le bp.le)]
  refine ⟨R,Rpos,Dlt,?_⟩
  intro f J W D hol inj fzero maps sc nn wc curved stable mass
  let a:=‖deriv f 0‖
  have ap:0 < a:=norm_pos_iff.mpr (univalent_analytic_deriv_ne_zero isOpen_ball hol inj (mem_ball_self rp))
  obtain ⟨filled,der⟩:=distort f hol inj fzero
  have sub:closedBall (0:ℂ) s⊆ball 0 r:=closedBall_subset_ball sr
  have under:∀ z∈ball (0:ℂ) (θ*a),(m/C^2)/a^2≤J z:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=filled (ball_subset_closedBall hz)
    have le:=(curved w (sub hw)).1
    have jn:=nn _ (maps (sub hw))
    have bd:=mul_self_le_mul_self (norm_nonneg _) (der w hw)
    rw [div_le_iff₀ (sq_pos_of_pos ap),div_le_iff₀ (sq_pos_of_pos cp)]
    calc
      m ≤ J (f w)*‖deriv f w‖^2 := le
      _ ≤ J (f w)*((C*a)^2) := mul_le_mul_of_nonneg_left (by simpa only [sq] using bd) jn
      _ = _ := by ring
  have lower:=scale a J ap sc nn under stable
  have incl:K⊆f '' closedBall (0:ℂ) s:=(closedBall_subset_closedBall (mul_le_mul_of_nonneg_left lower tp.le)).trans filled
  have inside:K⊆ball (0:ℂ) 1:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=incl hz;exact maps (sub hw)
  have upper:=mass K comp inside (fun z hz=>by obtain ⟨w,hw,rfl⟩:=incl hz;exact (curved w (sub hw)).2.2.trans Dlt.le)
  have lo:volume.real K*b≤∫ z in K,W z:=calc
    _ = ∫ _z in K,b := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const comp.measure_ne_top)
      ((wc.mono inside).integrableOn_compact comp) comp.measurableSet
      (fun z hz=>by obtain ⟨w,hw,rfl⟩:=incl hz;exact (curved w (sub hw)).2.1)
  exact small.not_ge (lo.trans upper)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_wide_stable_collar_at_positive_density
