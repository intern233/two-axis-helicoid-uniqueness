import TwoAxisHelicoid.PaperSubharmonicComparisonOnRelativelyCompactParameterWindows
import TwoAxisHelicoid.DiskMobiusDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

/-- A proper closed-substrip logarithmic potential cannot tend uniformly
to minus infinity on any finite tangential window of a true strip face.
A harmonic quadratic on the image rectangle, pulled back by the actual
analytic coordinate, creates a compact positive subharmonic superlevel
set if such collapse occurs. -/
theorem proper_substrip_subharmonic_potential_cannot_collapse_on_a_whole_face_window
    {J:ℂ→ℂ}(ja:AnalyticOnNhd ℂ J complexUnitDisk){L:ℝ}(lp:0<L)
    (above:∀z∈complexUnitDisk,0<(J z).re)(contact:(0:ℂ)∈closure (J '' complexUnitDisk))
    {G:ℂ→ℝ}(gc:∀z∈complexUnitDisk,ContinuousAt G z) {d:ℝ}(dp:0<d)
    (ga:∃τ>0,∀z∈complexUnitDisk,(J z).re<τ→|(J z).im|<d→AnalyticAt ℝ G z ∧ 0≤(Δ G) z)
    (proper:∀a b K:ℝ,0<a→b<L→∃r<1,∀z∈complexUnitDisk,r<‖z‖→(J z).re∈Icc a b→G z<K ∨ 0<G z):
    ∃B:ℝ,∀η>0,∃z∈complexUnitDisk,(J z).re<η ∧ |(J z).im|<d ∧ B≤G z:=by
  by_contra! collapse
  obtain ⟨δ,dp₁,small⟩:=collapse 0
  obtain ⟨τ,τp,nearLap⟩:=ga
  let γ:=min (min δ L) τ/2
  have gp:0<γ:=half_pos (lt_min (lt_min dp₁ lp) τp)
  have lowγ:γ<min (min δ L) τ:=half_lt_self (lt_min (lt_min dp₁ lp) τp)
  have gd:γ<δ:=(lowγ.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have gL:γ<L:=(lowγ.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have gτ:γ<τ:=lowγ.trans_le (min_le_right _ _)
  let κ:=(γ^2+d^2)/γ
  have span:κ*γ=γ^2+d^2:=div_mul_cancel₀ _ gp.ne'
  have κlarge:γ≤κ:=by
    apply (le_div_iff₀ gp).mpr
    nlinarith [sq_nonneg d]
  let Φ:=fun w:ℂ=>(w*w-(κ:ℂ)*w).re+d^2
  have formula(w:ℂ):Φ w=w.re^2-w.im^2-κ*w.re+d^2:=by simp [Φ,mul_re];ring
  have cp:Continuous Φ:=by dsimp [Φ];fun_prop
  have cap(w:ℂ)(pos:0≤w.re)(low:w.re≤γ):Φ w≤d^2-w.im^2:=by
    rw [formula]
    nlinarith [mul_le_mul_of_nonneg_right (low.trans κlarge) pos]
  have boundSide(w:ℂ)(pos:0≤w.re)(low:w.re≤γ)(p:0<Φ w):|w.im|<d:=by
    have cmp:=cap w pos low
    exact (sq_lt_sq.mp (show w.im^2<d^2 by linarith)).trans_eq (abs_of_pos dp)
  have top(w:ℂ)(ht:w.re=γ):Φ w≤0:=by rw [formula,ht,span];nlinarith [sq_nonneg w.im]
  let φ:=Φ ∘ J
  have ph:HarmonicOnNhd φ complexUnitDisk:=by
    intro z hz
    have a:AnalyticAt ℂ (fun x=>J x*J x-(κ:ℂ)*J x) z:=((ja z hz).mul (ja z hz)).sub (analyticAt_const.mul (ja z hz))
    exact a.harmonicAt_re.add (harmonicAt_const (d^2))
  have spos:0<Φ 0:=by simp [Φ];positivity
  have region:{w:ℂ|w.re<γ ∧ 0<Φ w}∈𝓝 0:=inter_mem (Complex.continuous_re.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show (0:ℂ).re<γ from gp)))
    (cp.continuousAt.preimage_mem_nhds (Ioi_mem_nhds spos))
  obtain ⟨w₀,good,hit⟩:=mem_closure_iff_nhds.mp contact _ region
  obtain ⟨z₀,z₀d,rfl⟩:=hit
  obtain ⟨cLow,cPos⟩:=good
  change 0<φ z₀ at cPos
  let M:=(|G z₀|+1)/(φ z₀)
  have mp:0<M:=div_pos (by positivity) cPos
  have at0:0<M*φ z₀+G z₀:=by dsimp only [M];rw [div_mul_cancel₀ _ cPos.ne'];linarith [neg_abs_le (G z₀)]
  let f:=fun w=>M*φ w+G w
  have fc(z:ℂ)(hz:z∈complexUnitDisk):ContinuousAt f z:=(continuousAt_const.mul (ph z hz).1.continuousAt).add (gc z hz)
  have fcs(z:ℂ)(hz:z∈complexUnitDisk)(below:(J z).re<γ)(pp:0<φ z):AnalyticAt ℝ f z ∧ 0≤(Δ f) z:=by
    have subh:=nearLap z hz (below.trans gτ) (boundSide _ (above z hz).le below.le pp)
    have ah:HarmonicAt (fun z=>M*φ z) z:=(ph z hz).const_smul (c:=M)
    have aa:=_root_.HarmonicAt.analyticAt ah
    refine ⟨aa.add subh.1,?_⟩
    change 0≤(Δ ((fun z=>M*φ z)+G)) z
    rw [aa.contDiffAt.laplacian_add subh.1.contDiffAt,ah.2.self_of_nhds,Pi.zero_apply,zero_add]
    exact subh.2
  let U:={z∈complexUnitDisk | (J z).re<γ ∧ 0<φ z ∧ 0<f z}
  have op:IsOpen U:=isOpen_iff_mem_nhds.mpr fun z hz=>by
    have cJ:ContinuousAt (fun q=>(J q).re) z:=Complex.continuous_re.continuousAt.comp (ja z hz.1).continuousAt
    exact inter_mem (isOpen_ball.mem_nhds hz.1) (inter_mem (cJ.preimage_mem_nhds (Iio_mem_nhds hz.2.1))
      (inter_mem ((ph z hz.1).1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz.2.2.1)) ((fc z hz.1).preimage_mem_nhds (Ioi_mem_nhds hz.2.2.2))))
  have inside(w:ℂ)(wu:w∈U):G w<0:=small w wu.1 (wu.2.1.trans gd) (boundSide _ (above w wu.1).le wu.2.1.le wu.2.2.1)
  obtain ⟨μ,μp,tiny⟩:=collapse (-(M*d^2))
  have mid(w:ℂ)(wu:w∈U):μ≤(J w).re:=by
    by_contra! low
    have less:=tiny w wu.1 low (boundSide _ (above w wu.1).le wu.2.1.le wu.2.2.1)
    have cap':φ w≤d^2:=by have :=cap (J w) (above w wu.1).le wu.2.1.le;change Φ (J w)≤_;nlinarith [sq_nonneg (J w).im]
    have big:=wu.2.2.2
    change 0<M*φ w+G w at big
    linarith [mul_le_mul_of_nonneg_left cap' mp.le]
  obtain ⟨r,r1,far⟩:=proper μ γ (-(M*d^2)) μp gL
  have compactSub:closure U⊆closedBall (0:ℂ) r:=by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! greater
    rcases far z hz.1 greater ⟨mid z hz,hz.2.1.le⟩ with lo|hi
    · have cap':φ z≤d^2:=by have :=cap (J z) (above z hz.1).le hz.2.1.le;change Φ (J z)≤_;nlinarith [sq_nonneg (J z).im]
      have pos:=hz.2.2.2
      change 0<M*φ z+G z at pos
      linarith [mul_le_mul_of_nonneg_left cap' mp.le]
    · exact (inside z hz).not_ge hi.le
  have rim:closure U⊆complexUnitDisk:=compactSub.trans (closedBall_subset_ball r1)
  have kc:IsCompact (closure U):=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure compactSub
  have nonpos(z:ℂ)(zc:z∈closure U)(out:z∉U):f z≤0:=by
    have zd:=rim zc
    have jc:ContinuousAt (fun w=>(J w).re) z:=Complex.continuous_re.continuousAt.comp (ja z zd).continuousAt
    have low:(J z).re≤γ:=le_of_tendsto_of_frequently jc.tendsto (mem_closure_iff_frequently.mp zc |>.mono (fun _ w=>w.2.1.le))
    have neg:G z≤0:=le_of_tendsto_of_frequently (gc z zd).tendsto (mem_closure_iff_frequently.mp zc |>.mono (fun w wu=>(inside w wu).le))
    by_contra! fpos
    have plus:0<φ z:=by
      change 0<M*φ z+G z at fpos
      exact pos_of_mul_pos_right (by linarith : 0<M*φ z) mp.le
    have strict:(J z).re<γ:=low.lt_of_ne (fun eq=>plus.not_ge (top (J z) eq))
    exact out ⟨zd,strict,plus,fpos⟩
  exact (nonpositive_subharmonic_on_compact_parameter_window op kc (fun z hz=>(fc z (rim hz)).continuousWithinAt)
    (fun z hz=>fcs z hz.1 hz.2.1 hz.2.2.1) nonpos z₀ ⟨z₀d,cLow,cPos,at0⟩).not_gt at0
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_substrip_subharmonic_potential_cannot_collapse_on_a_whole_face_window
