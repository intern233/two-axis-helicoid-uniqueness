import TwoAxisHelicoid.PaperRoundAnnularRadialClusterMaximality
import TwoAxisHelicoid.PaperGenuineLogarithmicCollarPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff

def rotatedRoundIdealMark {r:ℝ}(w:RoundEndIdealCircle r)(y:ℝ):RoundEndIdealCircle r:=
  ⟨(w:ℂ)*Complex.exp ((y:ℂ)*I),by simp [Complex.norm_exp,w.property]⟩

theorem rotated_round_ideal_marks_vary_continuously {r:ℝ}(w:RoundEndIdealCircle r):
    Continuous (fun y:ℝ=>(rotatedRoundIdealMark w y:ℂ)) ∧ rotatedRoundIdealMark w 0=w:=by
  constructor
  · change Continuous (fun y:ℝ=>(w:ℂ)*Complex.exp ((y:ℂ)*I))
    fun_prop
  · apply Subtype.ext; simp [rotatedRoundIdealMark]

theorem actual_exact_radial_point_has_positive_log_depth {r:ℝ}(rp:0<r)(w:RoundEndIdealCircle r)(y:ℝ)
    {η δ:ℝ}(pos:r<η)(bound:η<r*Real.exp δ):
    ∃x∈Ioo (0:ℝ) δ,(w:ℂ)*Complex.exp (⟨x,y⟩:ℂ)=roundIdealRadialPoint (rotatedRoundIdealMark w y) η:=by
  have gt:1<η/r:=(one_lt_div rp).mpr pos
  have ep:0<η/r:=zero_lt_one.trans gt
  refine ⟨Real.log (η/r),⟨Real.log_pos gt,?_⟩,?_⟩
  · apply (Real.log_lt_iff_lt_exp ep).mpr
    exact (div_lt_iff₀ rp).mpr (by simpa only [mul_comm r] using bound)
  · rw [←Complex.re_add_im (⟨Real.log (η/r),y⟩:ℂ),Complex.exp_add]
    change (w:ℂ)*(Complex.exp ((Real.log (η/r):ℝ):ℂ)*Complex.exp ((y:ℂ)*I))=_
    rw [←Complex.ofReal_exp,Real.exp_log ep]
    change _=(η/r) • ((w:ℂ)*Complex.exp ((y:ℂ)*I))
    rw [Complex.real_smul];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.rotated_round_ideal_marks_vary_continuously
#print axioms TwoAxisHelicoid.Paper.actual_exact_radial_point_has_positive_log_depth
