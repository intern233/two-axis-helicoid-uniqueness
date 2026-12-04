import TwoAxisHelicoid.PaperDyadicCentralDistortion
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
import TwoAxisHelicoid.PaperHarmonicDiskMobiusChords
import TwoAxisHelicoid.PaperSheetReciprocalDistortion
import TwoAxisHelicoid.PaperLogGraphMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff

/-- Geometric oscillation decay on exponentially growing logarithmic disks. -/
theorem dyadic_log_disk_harmonic_height_oscillation :
    ∃q D:ℝ,0 < q ∧ q < 1 ∧ 0 < D ∧ ∃J:ℕ,∀j:ℕ,J≤j →
      let R:ℝ:=2^(2*j+1)+1
      ∀Y G:ℂ→ℂ,∀h:ℂ→ℝ,∀p:ℂ,p≠0 →
      HarmonicOnNhd h complexUnitDisk → (∀w∈complexUnitDisk,0<h w) →
      MapsTo G (ball 0 R) complexUnitDisk → InjOn G (ball 0 R) →
      (∀z∈ball 0 R,ContinuousAt G z ∧ ContDiffAt ℝ ∞ Y (G z) ∧
        ∃l:ℝ,0<l ∧ ∀v:ℂ,(l/2)*‖v‖≤‖fderiv ℝ Y (G z) v‖ ∧ ‖fderiv ℝ Y (G z) v‖≤l*‖v‖) →
      (∀z∈ball 0 R,Y (G z)=Complex.exp z*p) →
      ∀z∈closedBall (0:ℂ) 1,|h (G z)-h (G 0)|≤D*q^j*h (G 0):=by
  obtain ⟨q,D,qp,qs,dp,centers⟩:=dyadic_bounded_distortion_center (K:=4) (by norm_num)
  let H:=max 1 D
  have h1:1≤H:=le_max_left _ _
  have hD:D≤H:=le_max_right _ _
  have hp':0 < H:=by linarith
  have lim:Tendsto (fun j:ℕ=>H*q^j) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qs).const_mul H
  obtain ⟨J,small⟩:=eventually_atTop.mp (lim (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨q,64*H,qp,qs,by positivity,J,?_⟩
  intro j hj R
  let r:ℝ:=2^(2*j+1)
  have r1:1≤r:=one_le_pow₀ (by norm_num)
  let center:=centers (2*j)
  let U:=ball (0:ℂ) (r+1)
  have op:IsOpen U:=isOpen_ball
  have sub:closedBall (0:ℂ) r⊆U:=closedBall_subset_ball (by linarith)
  have sub1:closedBall (0:ℂ) 1⊆U:=closedBall_subset_ball (by linarith)
  have zero:(0:ℂ)∈U:=mem_ball_self (by linarith)
  intro Y G h p pn harm hp image inj regular eq
  let a:=G 0
  have ha:a∈complexUnitDisk:=image zero
  let W:=diskMobius a ∘ G
  have data(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z) ∧
      ∀v:ℂ,‖fderiv ℝ G z v‖^2≤4*|(fderiv ℝ G z).det| *‖v‖^2:=by
    obtain ⟨cont,sm,l,lp,b⟩:=regular z hz
    exact logarithmic_projection_section_bounded_distortion pn cont sm lp b
      (by filter_upwards [op.mem_nhds hz] with v hv;exact eq v hv)
  have ws(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ W z:=
    ((diskMobius_analyticAt ha (image hz)).contDiffAt.restrict_scalars ℝ).comp z (data z hz).1
  have wi(z:ℂ)(hz:z∈U):Injective (fderiv ℝ W z):=by
    have dM: DifferentiableAt ℝ (diskMobius (-a)) (W z):=
      ((diskMobius_analyticAt (diskMobius_neg_mem ha) (diskMobius_mapsTo ha (image hz))).differentiableAt.restrictScalars ℝ)
    have rev:diskMobius (-a) ∘ W =ᶠ[𝓝 z] G:=by
      filter_upwards [op.mem_nhds hz] with t ht
      exact diskMobius_inverse ha (image ht)
    intro v w e
    apply (data z hz).2.1
    rw [←rev.fderiv_eq,fderiv_comp z dM ((ws z hz).differentiableAt (by simp))]
    exact congrArg (fderiv ℝ (diskMobius (-a)) (W z)) e
  have injW:InjOn W U:=by
    intro z hz w hw eqw
    apply inj hz hw
    simpa only [W,comp_apply,diskMobius_inverse ha (image hz),diskMobius_inverse ha (image hw)]
      using congrArg (diskMobius (-a)) eqw
  obtain ⟨e,src,ev⟩:=regular_injective_planar_chart op ws wi injW
  have wb(z:ℂ)(hz:z∈U)(v:ℂ):‖fderiv ℝ W z v‖^2≤4*|(fderiv ℝ W z).det| *‖v‖^2:=by
    have d:=data z hz
    have opg:=opnorm_square_of_directional_bound (fderiv ℝ G z) (by positivity) d.2.2
    have bound:=holomorphic_postcomp_real_distortion (d.1.differentiableAt (by simp))
      (diskMobius_analyticAt ha (image hz)).differentiableAt opg
    have normbd:= (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      ((fderiv ℝ W z).le_opNorm v)
    rw [mul_pow] at normbd
    exact normbd.trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  have distbd:=center e (src ▸ sub) (fun z hz=>by
      rw [ev];exact (show ‖W z‖<1 by simpa [W] using (diskMobius_mapsTo ha (image (sub (ball_subset_closedBall hz))))).le)
    (fun z _ hz=> by rw [ev];exact (ws z (sub (by simpa using hz))).of_le (by simp))
    (fun z _ hz v=>by rw [ev];exact wb z (sub (by simpa using hz)) v)
  intro z hz
  have close:=distbd z hz
  rw [ev] at close
  have w0:W 0=0:=by simp [W,a,diskMobius]
  rw [w0,dist_zero_right] at close
  have qp':0 ≤ q^j:=pow_nonneg qp.le _
  have prod:0 ≤ H*q^j:=mul_nonneg hp'.le qp'
  have ds:D≤H^2:=by nlinarith
  have poweq:q^(2*j)=(q^j)^2:=by rw [mul_comm,pow_mul]
  rw [poweq] at close
  have square:‖W z‖^2≤(H*q^j)^2:=by rw [mul_pow];exact close.trans (mul_le_mul_of_nonneg_right ds (sq_nonneg _))
  have bd:= (sq_le_sq₀ (norm_nonneg (W z)) prod).mp square
  have est:=positive_harmonic_pseudodisk_chord harm hp ha (image (sub1 hz)) (bd.trans (small j hj).le)
  have bnd:=mul_le_mul_of_nonneg_left bd (show 0≤64*h a by have := hp a ha;positivity)
  dsimp only [a,W,comp_apply] at *
  nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dyadic_log_disk_harmonic_height_oscillation
