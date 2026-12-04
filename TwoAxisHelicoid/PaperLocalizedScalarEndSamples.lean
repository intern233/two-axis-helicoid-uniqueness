import TwoAxisHelicoid.PaperOpenSideHolomorphicPoleImpossible
import TwoAxisHelicoid.PaperFiniteModulusArcHeightBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology
/-- Every open arc of a finite-modulus annular boundary admits points
arbitrarily close in radius at which a given holomorphic scalar is
uniformly bounded. The bound can depend on both the arc and the scalar. -/
theorem bounded_holomorphic_samples_on_every_annular_arc {W:ℂ→ℂ} {r R:ℝ} (rp:0<r) (rR:r<R)
    (hol:∀z:ℂ,r<‖z‖→‖z‖<R→DifferentiableAt ℂ W z) {u:ℂ} (hu:‖u‖=r) {V:Set ℂ} (nv:V∈𝓝 u) :
    ∃B:ℝ,∀d:ℝ,r<d→∃z∈V,r<‖z‖ ∧ ‖z‖<d ∧ ‖W z‖≤B := by
  by_contra! esc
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
  have close (w:ℂ) (xp:0<w.re) (xt:w.re<A) (yt:|w.im|≤A):J w∈V ∧ ‖J w‖<R := by
    apply around
    rw [mem_ball_zero_iff]
    have n:=Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos xp] at n
    dsimp [A] at xt yt
    linarith
  have lower (w:ℂ) (xp:0<w.re):r<‖J w‖:=by
    rw [normJ]
    simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr xp) rp
  apply no_uniform_holomorphic_norm_on_open_edge (W:=W ∘ J) ap (fun w xp xt yt=>
    (hol _ (lower w xp) (close w xp xt yt.le).2).comp w (differentiableAt_const u |>.mul Complex.differentiableAt_exp))
  intro B
  obtain ⟨d,rd,bd⟩:=esc B
  have lim:Continuous (fun x:ℝ=>r*Real.exp x):=continuous_const.mul Real.continuous_exp
  obtain ⟨δ,δp,sub⟩:=Metric.mem_nhds_iff.mp
    (lim.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show r*Real.exp 0<d by simpa using rd)))
  refine ⟨min δ A,lt_min δp ap,?_⟩
  intro w xp xx yy
  apply bd _ (close w xp (lt_min_iff.mp xx).2 (by linarith)).1 (lower w xp)
  rw [normJ]
  apply sub
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos xp]
  exact (lt_min_iff.mp xx).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_holomorphic_samples_on_every_annular_arc

