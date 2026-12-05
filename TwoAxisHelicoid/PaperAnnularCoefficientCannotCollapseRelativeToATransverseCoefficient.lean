import TwoAxisHelicoid.PaperHolomorphicZeroBoundaryOnOpenEdges
import TwoAxisHelicoid.AnnularEndInverseEscape
import Mathlib.Analysis.Analytic.IsolatedZeros
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology

/-- If a ratio of two analytic coefficients converges uniformly to zero
at an open arc of a round inner circle, the numerator vanishes identically
on the connected annulus. It may have zeros accumulating at the circle. -/
theorem annular_coefficient_zero_of_uniform_relative_decay_on_an_ideal_neighborhood
    {f g:ℂ→ℂ} {r R:ℝ} (rp:0<r) (rR:r<R)
    (af:AnalyticOnNhd ℂ f {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (ag:AnalyticOnNhd ℂ g {z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    {u:ℂ} (hu:‖u‖=r) {V:Set ℂ} (nv:V∈𝓝 u)
    (small:∀ε:ℝ,0<ε→∃d:ℝ,r<d ∧ ∀z∈V,r<‖z‖→‖z‖<d→g z≠0 ∧ ‖f z‖<ε*‖g z‖) :
    EqOn f 0 {z:ℂ|r<‖z‖ ∧ ‖z‖<R} := by
  let J:=fun w:ℂ=>u*Complex.exp w
  have j0:J 0=u:=by simp [J]
  have cj:Continuous J:=continuous_const.mul Complex.continuous_exp
  have normJ (w:ℂ):‖J w‖=r*Real.exp w.re:=by simp only [J,norm_mul,hu,Complex.norm_exp]
  obtain ⟨d,rd,one⟩:=small 1 zero_lt_one
  have near:J ⁻¹' (V∩{z:ℂ|‖z‖<min R d})∈𝓝 (0:ℂ):=by
    apply cj.continuousAt.preimage_mem_nhds
    rw [j0]
    exact inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (hu.trans_lt (lt_min rR rd)))
  obtain ⟨ρ,ρp,inside⟩:=Metric.mem_nhds_iff.mp near
  let A:=ρ/4
  have ap:0<A:=by dsimp [A];positivity
  have region (w:ℂ) (pos:0<w.re) (cut:w.re<A) (y:|w.im|≤A):
      J w∈V ∧ r<‖J w‖ ∧ ‖J w‖<R ∧ g (J w)≠0 := by
    have wb:w∈ball (0:ℂ) ρ:=by
      rw [mem_ball_zero_iff]
      have n:=Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos pos] at n
      dsimp [A] at cut y
      linarith
    have ⟨inV,lt⟩:=inside wb
    have above:r<‖J w‖:=by rw [normJ];simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr pos) rp
    exact ⟨inV,above,(lt_min_iff.mp lt).1,(one _ inV above (lt_min_iff.mp lt).2).1⟩
  let W:=fun w:ℂ=>f (J w)/g (J w)
  obtain ⟨T,tp,ta,zero⟩:=holomorphic_zero_on_an_open_edge_vanishes_on_an_interior_interval (W:=W) ap (by
    intro w wp wa wi
    obtain ⟨_,lo,hi,nz⟩:=region w wp wa wi.le
    have dj: DifferentiableAt ℂ J w := (differentiableAt_const u).mul Complex.differentiableAt_exp
    exact ((af _ ⟨lo,hi⟩).differentiableAt.div (ag _ ⟨lo,hi⟩).differentiableAt nz).comp w dj) (by
    intro ε ep
    obtain ⟨D,rd,cut⟩:=small ε ep
    have cont:Continuous (fun t:ℝ=>r*Real.exp t):=continuous_const.mul Real.continuous_exp
    obtain ⟨d,dp,nb⟩:=Metric.mem_nhds_iff.mp (cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show r*Real.exp 0<D by simpa using rd)))
    refine ⟨min d A,lt_min dp ap,?_⟩
    intro w wp wl wi
    obtain ⟨inV,above,_,nz⟩:=region w wp (wl.trans_le (min_le_right ..)) (by linarith)
    have upper:‖J w‖<D:=by
      rw [normJ];apply nb
      rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos wp];exact wl.trans_le (min_le_left ..)
    rw [show W w=f (J w)/g (J w) from rfl,norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr nz)).mpr (cut _ inV above upper).2)
  let t₀:=T/2
  have p0:0<t₀:=half_pos tp
  have pT:t₀<T:=half_lt_self tp
  have realreg (t:ℝ)(p:0<t)(lt:t<T) : J (t:ℂ)∈{z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ g (J (t:ℂ))≠0 := by
    obtain ⟨_,lo,hi,nz⟩:=region (t:ℂ) p (lt.trans ta) (by simpa using ap.le)
    exact ⟨⟨lo,hi⟩,nz⟩
  have path:Tendsto (fun t:ℝ=>J (t:ℂ)) (𝓝[>] t₀) (𝓝[≠] (J (t₀:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(cj.comp Complex.continuous_ofReal).continuousAt.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t greater
    intro eq
    have norms:=congrArg norm eq
    rw [normJ,normJ] at norms
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show t₀<t from greater)) rp).ne norms.symm
  apply af.eqOn_zero_of_preconnected_of_frequently_eq_zero (complex_open_annulus_isPreconnected rp.le) (realreg t₀ p0 pT).1
  by_contra none
  have nonzero:∀ᶠ z in 𝓝[≠] (J (t₀:ℂ)),f z≠0:=not_frequently.mp none
  have ev:∀ᶠ t:ℝ in 𝓝[>] t₀,t₀<t ∧ t<T ∧ f (J (t:ℂ))≠0:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pT),path.eventually nonzero] with t greater less away
    exact ⟨greater,less,away⟩
  obtain ⟨t,lb,ub,nz⟩:=ev.exists
  have pt:=p0.trans (show t₀<t from lb)
  have val:=zero t pt ub
  exact nz ((div_eq_zero_iff.mp val).resolve_right (realreg t pt ub).2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.annular_coefficient_zero_of_uniform_relative_decay_on_an_ideal_neighborhood
