import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
import TwoAxisHelicoid.PaperHarmonicDiskMobiusChords
import TwoAxisHelicoid.PaperSheetReciprocalDistortion
import TwoAxisHelicoid.PaperLogGraphMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff

/-- On a sufficiently large logarithmic disk over which a transverse
immersion has an injective section of bounded distortion, every positive
harmonic height on its conformal parameter disk has arbitrarily small
relative oscillation on the central unit log disk. -/
theorem large_log_disk_harmonic_height_oscillation {ε:ℝ}(ep:0<ε):
    ∃R:ℝ,1<R ∧ ∀Y G:ℂ→ℂ,∀h:ℂ→ℝ,∀p:ℂ,p≠0 →
      HarmonicOnNhd h complexUnitDisk → (∀w∈complexUnitDisk,0<h w) →
      MapsTo G (ball 0 R) complexUnitDisk → InjOn G (ball 0 R) →
      (∀z∈ball 0 R,ContinuousAt G z ∧ ContDiffAt ℝ ∞ Y (G z) ∧
        ∃l:ℝ,0<l ∧ ∀v:ℂ,(l/2)*‖v‖≤‖fderiv ℝ Y (G z) v‖ ∧ ‖fderiv ℝ Y (G z) v‖≤l*‖v‖) →
      (∀z∈ball 0 R,Y (G z)=Complex.exp z*p) →
      ∀z∈closedBall (0:ℂ) 1,|h (G z)-h (G 0)|<ε*h (G 0):=by
  let δ:=min (1/4:ℝ) (ε/64)
  have dp:0<δ:=lt_min (by norm_num) (by positivity)
  obtain ⟨r,r1,center⟩:=bounded_distortion_large_disk_small_center (K:=4) (by norm_num) dp
  let U:=ball (0:ℂ) (r+1)
  have op:IsOpen U:=isOpen_ball
  have sub:closedBall (0:ℂ) r⊆U:=closedBall_subset_ball (by linarith)
  have sub1:closedBall (0:ℂ) 1⊆U:=closedBall_subset_ball (by linarith)
  have zero:(0:ℂ)∈U:=mem_ball_self (by linarith)
  refine ⟨r+1,by linarith,?_⟩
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
  have close:=distbd z hz 0 (by simp)
  rw [ev] at close
  have w0:W 0=0:=by simp [W,a,diskMobius]
  rw [w0,dist_zero_right] at close
  have est:=positive_harmonic_pseudodisk_chord harm hp ha (image (sub1 hz)) (close.le.trans (min_le_left _ _))
  have hh:=hp a ha
  have small:‖W z‖<ε/64:=close.trans_le (min_le_right _ _)
  have hmul:=mul_lt_mul_of_pos_left small (show 0<64*h a by positivity)
  exact est.trans_lt (by dsimp only [a,W,comp_apply] at *;nlinarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.large_log_disk_harmonic_height_oscillation
