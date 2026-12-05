import TwoAxisHelicoid.PaperAnnularBoundaryGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology
/-- A holomorphic collar map approaching its inner radius cannot
move away from that circle faster than a fixed radial power. -/
theorem annular_inner_boundary_power_distortion {f:ℂ→ℂ}{r b M:ℝ}
    (rp:0<r)(rb:r<b)
    (analytic:∀z:ℂ,r<‖z‖→‖z‖≤b→DifferentiableAt ℂ f z)
    (outer:∀z:ℂ,‖z‖=b→‖f z‖≤M)
    (innerLimit:∀ε:ℝ,0<ε→∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→‖z‖<t→‖f z‖≤r+ε):
    ∃n:ℕ,∀z:ℂ,r<‖z‖→‖z‖≤b→ ‖f z‖ ≤ r*(‖z‖/r)^n:=by
  have bp:0<b:=rp.trans rb
  obtain ⟨n,high⟩:=pow_unbounded_of_one_lt (M/r) ((one_lt_div rp).mpr rb)
  let g(z:ℂ):=f z/((z/(r:ℂ))^n)
  have gn(z:ℂ):‖g z‖=‖f z‖/(‖z‖/r)^n:=by
    simp [g,norm_pow,Real.norm_of_nonneg rp.le]
  refine ⟨n,?_⟩
  intro z rz zb
  have positive:(0:ℝ)<(‖z‖/r)^n:=pow_pos (div_pos (rp.trans rz) rp) _
  apply (div_le_iff₀ positive).mp
  rw [←gn]
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨t,rt,thin⟩:=innerLimit ε ep
  let a:ℝ:=(r+min t ‖z‖)/2
  have ar:r<a:=by dsimp [a];linarith [lt_min rt rz]
  have az:a<‖z‖:=by dsimp [a];linarith [min_le_right t ‖z‖]
  have at':a<t:=by dsimp [a];linarith [min_le_left t ‖z‖]
  refine annular_norm_le_from_two_circles (f:=g) (a:=a) (b:=b) (fun w lo hi=>?_) (fun w edge=>?_) az.le zb
  · have pos:r<‖w‖:=ar.trans_le lo
    exact (analytic w pos hi).div (((differentiableAt_id.div_const (r:ℂ)).pow n)) (pow_ne_zero _
      (div_ne_zero (norm_pos_iff.mp (rp.trans pos)) (Complex.ofReal_ne_zero.mpr rp.ne')))
  · rw [gn]
    rcases edge with e|e
    · have lo:r<‖w‖:=e ▸ ar
      have cap:=thin w lo (e ▸ at')
      apply (div_le_iff₀ (pow_pos (div_pos (rp.trans lo) rp) n)).mpr
      exact cap.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ((one_le_div rp).mpr lo.le)))
    · rw [e]
      apply (div_le_iff₀ (pow_pos (div_pos bp rp) n)).mpr
      have H:M< r*(b/r)^n:=by
        have h:=(div_lt_iff₀ rp).mp high
        linarith only [h,mul_comm ((b/r)^n) r]
      exact (outer w e).trans (H.le.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos (div_pos bp rp) n).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.annular_inner_boundary_power_distortion
