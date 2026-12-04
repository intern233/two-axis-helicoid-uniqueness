import TwoAxisHelicoid.PaperParabolicExponentialAbsorption
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric
def parabolicTruncation (L R α:ℝ):Set ℂ:={z|L≤z.re ∧ z.re≤R ∧ |z.im|≤z.re^(1+α)/2}

theorem parabolicTruncation_compact {L R α:ℝ} (lp:1≤L) (ap:0≤α):IsCompact (parabolicTruncation L R α):=by
  have pow:Continuous (fun z:ℂ=>z.re^(1+α)/2):=((Real.continuous_rpow_const (by linarith : 0≤1+α)).comp Complex.continuous_re).div_const _
  have closed:IsClosed (parabolicTruncation L R α):=(isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le Complex.continuous_im.abs pow))
  apply (isCompact_closedBall (0:ℂ) (2*R^(1+α))).of_isClosed_subset closed
  intro z hz
  have x:1≤z.re:=lp.trans hz.1
  have pos:0≤z.re^(1+α):=Real.rpow_nonneg (zero_le_one.trans x) _
  have u:=parabolic_wedge_norm x ap (hz.2.2.trans (by linarith))
  rw [mem_closedBall,dist_zero_right]
  exact u.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans x) hz.2.1 (by linarith)) (by norm_num))

theorem parabolicTruncation_inside {L R X α:ℝ} (lp:1≤L) (xl:X<L):parabolicTruncation L R α⊆parabolicWedge X α:=by
  rintro z ⟨t,_,side⟩
  have p:0<z.re^(1+α):=Real.rpow_pos_of_pos ((zero_lt_one.trans_le lp).trans_le t) _
  exact ⟨xl.trans_le t,side.trans_lt (by linarith)⟩

theorem parabolicTruncation_nhds {L R α:ℝ} (ap:0≤α) {z:ℂ} (hl:L<z.re) (hr:z.re<R) (side:|z.im|<z.re^(1+α)/2):parabolicTruncation L R α∈𝓝 z:=by
  have p:Continuous (fun z:ℂ=>z.re^(1+α)/2):=((Real.continuous_rpow_const (by linarith : 0≤1+α)).comp Complex.continuous_re).div_const _
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hl,Complex.continuous_re.continuousAt.eventually_lt_const hr,
    (Complex.continuous_im.abs.continuousAt.eventually_lt p.continuousAt side)] with w a b c
  exact ⟨a.le,b.le,c.le⟩

theorem parabolicTruncation_axis {L R α x:ℝ} (xp:0≤x) (hl:L≤x) (hr:x≤R):(x:ℂ)∈parabolicTruncation L R α:=
  ⟨hl,hr,by change |(0:ℝ)|≤x^(1+α)/2;rw [abs_zero];exact div_nonneg (Real.rpow_nonneg xp _) (by norm_num)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicTruncation_compact
#print axioms TwoAxisHelicoid.Paper.parabolicTruncation_nhds
