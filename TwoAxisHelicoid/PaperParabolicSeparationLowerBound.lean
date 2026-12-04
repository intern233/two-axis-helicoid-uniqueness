import TwoAxisHelicoid.PaperParabolicEllipticMaximum
import TwoAxisHelicoid.PaperParabolicBarrierSides
import TwoAxisHelicoid.PaperParabolicOperatorLinearity
import TwoAxisHelicoid.PaperParabolicComparisonAtInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped ContDiff

theorem parabolicWedge_open (X:ℝ) {α:ℝ} (ap:0≤α):IsOpen (parabolicWedge X α):=by
  have p:Continuous (fun z:ℂ=>z.re^(1+α)):=(Real.continuous_rpow_const (by linarith : 0≤1+α)).comp Complex.continuous_re
  exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im.abs p)

theorem parabolic_positive_separation_lower {X α:ℝ} (ap:0<α) (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ)
    (w:ℂ→ℝ) (smooth:ContDiffOn ℝ 2 w (parabolicWedge X α))
    (positive:∀z∈parabolicWedge X α,0<w z) (solution:∀z∈parabolicWedge X α,parabolicOp a b w z=0)
    (close:parabolicExponentialCoefficients a b X α):
    ∃ε:ℝ,0<ε ∧ ∀ᶠ x:ℝ in atTop,ε/x≤w (x:ℂ):=by
  let β:ℝ:=min (1/20) ((α/(1+α))/2)
  let m:ℝ:=1+β
  let η:ℝ:=(m-1)/4
  have da:0<1+α:=by linarith
  have bp:0<β:=lt_min (by norm_num) (by positivity)
  have bnd:β≤1/20:=min_le_left _ _
  have bq:β<α/(1+α):=(min_le_right ..).trans_lt (half_lt_self (div_pos ap da))
  have bm:= (lt_div_iff₀ da).mp bq
  have mh:1<m:=by dsimp [m];linarith
  have mb:m≤11/10:=by dsimp [m];linarith
  have ep:0<η:=by dsimp [η];linarith
  have crit:1+(1+α)*(m-2)<0:=by dsimp [m];nlinarith
  let B:=parabolicBarrier m η
  have sb:=parabolicBarrier_side_nonpos ap (by linarith : m<2) crit ep
  have pe:=parabolic_perturbed_barrier a b ap.le mh mb close
  have ee:=parabolic_eventually_elliptic close
  obtain ⟨N,all⟩:=eventually_atTop.mp (sb.and (pe.and ee))
  let L:=max (max (X+1) N) 1
  have lp:1≤L:=le_max_right ..
  have xl:X<L:=lt_of_lt_of_le (lt_add_one X) ((le_max_left ..).trans (le_max_left ..))
  have nl:N≤L:=(le_max_right ..).trans (le_max_left ..)
  have ws {z} (hz:z∈parabolicWedge X α):ContDiffAt ℝ 2 w z:=(smooth z hz).contDiffAt ((parabolicWedge_open _ ap.le).mem_nhds hz)
  have inside {R:ℝ}:parabolicTruncation L R α⊆parabolicWedge X α:=parabolicTruncation_inside lp xl
  have closed:=parabolicTruncation_compact (R:=L) lp ap.le
  obtain ⟨p,hp,minw⟩:=closed.exists_isMinOn ⟨(L:ℂ),parabolicTruncation_axis ((zero_le_one.trans lp)) le_rfl le_rfl⟩ (smooth.continuousOn.mono inside)
  let ε:=w p/2
  have eps:0<ε:=half_pos (positive p (inside hp))
  let v:=fun z:ℂ=>ε*B z-w z
  have bs {z:ℂ} (lz:L≤z.re):ContDiffAt ℝ 2 B z:=by
    have nz:z≠0:=fun e=>by rw [e,zero_re] at lz;linarith
    exact (parabolicBarrier_smooth m η nz).of_le (by simp)
  have vl (z) (h:z∈parabolicTruncation L L α):v z≤0:=by
    have up:=parabolicBarrier_upper mh.le ep.le (lp.trans h.1)
    have div:(2:ℝ)/z.re≤2:=(div_le_iff₀ (by linarith [lp.trans h.1])).mpr (by linarith [lp.trans h.1])
    have u:=mul_le_mul_of_nonneg_left (up.trans div) eps.le
    have q:w p≤w z:=minw h
    change ε*B z-w z≤0;change ε*B z≤ε*2 at u
    dsimp [ε] at u ⊢;linarith
  have vs (z:ℂ) (lz:L≤z.re) (sd:|z.im|=z.re^(1+α)/2):v z≤0:=by
    have bd:= (all z.re (nl.trans lz)).1 z rfl sd
    have hz:z∈parabolicWedge X α:=inside (R:=z.re) ⟨lz,le_rfl,sd.le⟩
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos eps.le bd).trans (positive z hz).le)
  have tail (z:ℂ) (lz:L≤z.re) (sd:|z.im|≤z.re^(1+α)/2):v z≤2*ε/z.re:=by
    have hz:z∈parabolicWedge X α:=inside (R:=z.re) ⟨lz,le_rfl,sd⟩
    have up:=parabolicBarrier_upper mh.le ep.le (lp.trans lz)
    calc ε*B z-w z≤ε*B z:=sub_le_self _ (positive _ hz).le
         _≤ε*(2/z.re):=mul_le_mul_of_nonneg_left up eps.le
         _=2*ε/z.re:=by ring
  have no (z:ℂ) (lz:L<z.re) (sd:|z.im|<z.re^(1+α)/2):¬IsLocalMax v z:=by
    intro mx
    have hz:z∈parabolicWedge X α:=inside (R:=z.re) ⟨lz.le,le_rfl,sd.le⟩
    have good:= (all z.re (nl.trans lz.le)).2
    have sB:=bs lz.le
    have sw:=ws hz
    have el:=parabolicOp_at_maximum a b ((contDiffAt_const.mul sB).sub sw) mx (good.2 z hz rfl)
    have eq:=parabolicOp_linear_sub a b ε sB sw
    have test:0<parabolicOp a b B z:=good.1 z hz rfl
    rw [solution z hz,sub_zero] at eq
    exact (mul_pos eps test).not_ge (eq ▸ el)
  have compare:=parabolic_compare_unbounded (D:=2*ε) lp ap.le v (fun R z hz=>
    ((contDiffAt_const.mul (bs hz.1)).sub (ws (inside hz))).continuousAt.continuousWithinAt) vl vs tail no
  refine ⟨ε,eps,?_⟩
  filter_upwards [eventually_ge_atTop L] with x hx
  have h:=compare x hx
  have low:=mul_le_mul_of_nonneg_left (parabolicBarrier_horizontal m η x (zero_lt_one.trans_le (lp.trans hx))) eps.le
  change ε*B (x:ℂ)-w (x:ℂ)≤0 at h
  calc ε/x=ε*(1/x):=by ring
       _≤ε*B (x:ℂ):=low
       _≤w (x:ℂ):=sub_nonpos.mp h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_positive_separation_lower
