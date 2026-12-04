import TwoAxisHelicoid.PaperOpenSideHarmonicEscapeImpossible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology
/-- On a positive-radius conformal annulus a scalar holomorphic
function cannot go uniformly to positive real infinity over any open
arc of the inner circle, even if it has arbitrary singularities there. -/
theorem finite_modulus_local_arc_cannot_escape_in_height {W:ℂ→ℂ} {r R:ℝ} (rp:0<r) (rR:r<R)
    (hol:∀z:ℂ,r<‖z‖→‖z‖<R→DifferentiableAt ℂ W z) {u:ℂ} (hu:‖u‖=r) {V:Set ℂ} (nv:V∈𝓝 u) :
    ¬∀B:ℝ,∃d:ℝ,r<d ∧ ∀z∈V,r<‖z‖→‖z‖<d→B<(W z).re := by
  let J:ℂ→ℂ:=fun w=>u*Complex.exp w
  have j0:J 0=u:=by simp [J]
  have cj:Continuous J:=continuous_const.mul Complex.continuous_exp
  have normJ (w:ℂ):‖J w‖=r*Real.exp w.re:=by simp only [J,norm_mul,hu,Complex.norm_exp]
  have neighborhood : J ⁻¹' (V ∩ {z:ℂ|‖z‖<R})∈𝓝 (0:ℂ) := by
    apply cj.continuousAt.preimage_mem_nhds
    rw [j0]
    exact inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖<R from hu.trans_lt rR))
  obtain ⟨ε,ep,around⟩:=Metric.mem_nhds_iff.mp neighborhood
  let A:=ε/4
  have ap:0<A:=by dsimp [A];positivity
  have close (w:ℂ) (xp:0<w.re) (xt:w.re<A) (yt:|w.im|≤A):
      J w∈V ∧ ‖J w‖<R := by
    apply around
    rw [mem_ball_zero_iff]
    have n:=Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos xp] at n
    dsimp [A] at xt yt
    linarith
  have lower (w:ℂ) (xp:0<w.re): r<‖J w‖ := by
    rw [normJ]
    simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xp) rp
  apply fun h=>no_uniform_positive_real_part_on_open_edge (W:=W ∘ J) ap (fun w xp xt yt=>
    (hol _ (lower w xp) (close w xp xt yt.le).2).comp w (differentiableAt_const u |>.mul Complex.differentiableAt_exp)) ?_
  intro B
  obtain ⟨d,rd,bd⟩:=h B
  have lim:Continuous (fun x:ℝ=>r*Real.exp x):=continuous_const.mul Real.continuous_exp
  have near : (fun x:ℝ=>r*Real.exp x) ⁻¹' Iio d ∈ 𝓝 (0:ℝ) :=
    lim.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using rd))
  obtain ⟨δ,δp,sub⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨min δ A,lt_min δp ap,?_⟩
  intro w xp xx yy
  apply bd _ (close w xp (lt_min_iff.mp xx).2 (by linarith)).1 (lower w xp)
  rw [normJ]
  apply sub
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp]
  exact (lt_min_iff.mp xx).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_modulus_local_arc_cannot_escape_in_height

