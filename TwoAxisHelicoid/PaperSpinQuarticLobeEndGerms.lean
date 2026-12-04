import TwoAxisHelicoid.PaperSpinQuarticLobeCut

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric
open scoped Manifold ContDiff

theorem spinQuarticLobeLimit_smooth {u:ℝ} (hu:u^2<1/4) : ContDiffAt ℝ ∞ spinQuarticLobeLimit u := by
  have hs:ContDiffAt ℝ ∞ (fun x:ℝ=>Real.sqrt (1-4*x^2)) u :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt (by change 1-4*u^2≠0;linarith)
  have hd:ContDiffAt ℝ ∞ spinSaddleVerticalDenom u:=(contDiffAt_const.add hs).div_const 2
  exact hd.sqrt (spinSaddleVerticalDenom_pos u).ne'

theorem spinQuarticLobeLimit_decreasing {u:ℝ} (up:0<u) (hu:u^2<1/4) : deriv spinQuarticLobeLimit u<0 := by
  have pos:0<1-4*u^2:=by linarith
  have d:HasDerivAt (fun x:ℝ=>1-4*x^2) (-(8*u)) u:=by
    convert (((hasDerivAt_id u).pow 2).const_mul 4).const_sub 1 using 1 <;> simp [mul_comm]; ring
  have dh:=d.sqrt pos.ne'
  have dd:HasDerivAt spinSaddleVerticalDenom ((-(8*u)/(2*Real.sqrt (1-4*u^2)))/2) u:=(dh.const_add 1).div_const 2
  have df:=dd.sqrt (spinSaddleVerticalDenom_pos u).ne'
  rw [show deriv spinQuarticLobeLimit u=_ from df.deriv]
  apply div_neg_of_neg_of_pos
  · apply div_neg_of_neg_of_pos _ (by norm_num)
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · positivity [spinSaddleVerticalDenom_pos u]

theorem spinQuarticLobeLimit_ordinate {u:ℝ} (up:0<u) (hu:u^2<1/4) :
    Real.sqrt (1-(spinQuarticLobeLimit u)^2)=spinSaddleVerticalRead u := by
  rw [spinQuarticLobeLimit_sq,←spinSaddleVerticalRead_square hu,Real.sqrt_sq]
  exact div_nonneg up.le (Real.sqrt_nonneg _)

theorem spinQuarticLobeLimit_arm {a e u:ℝ} (n:Bool) (ap:0<a) (big:2*a<u) (small:u^2<1/4) :
    spinQuarticLobe (!n) (-spinQuarticLobeLimit u)=spinSaddlePhysicalArm spinPlanarSaddleChart a e true n u ∧
    spinQuarticLobe (!n) (spinQuarticLobeLimit u)=spinSaddlePhysicalArm spinPlanarSaddleChart a e true (!n) (-u) := by
  have up:0<u:=by linarith
  have ab:2*a≤|u|:=by rw [abs_of_pos up];exact big.le
  have G:=spinSaddleGraph_tails (e:=e) ap ab
  have Gn:=spinSaddleGraph_tails (e:=e) ap (show 2*a≤|-u| by rwa [abs_neg])
  rw [abs_of_pos up] at G
  rw [abs_neg,abs_of_pos up] at Gn
  have od:=spinQuarticLobeLimit_ordinate up small
  have mul:spinQuarticLobeLimit u*spinSaddleVerticalRead u=u:=
    by
    change spinQuarticLobeLimit u*(u/spinQuarticLobeLimit u)=u
    rw [mul_comm,div_mul_cancel₀ _ (spinQuarticLobeLimit_pos u).ne']
  have negread:spinSaddleVerticalRead (-u)= -spinSaddleVerticalRead u:=by
    simp [spinSaddleVerticalRead,spinSaddleVerticalDenom,neg_div]
  cases n <;> constructor <;> apply Complex.ext
  all_goals simp [spinQuarticLobe,spinMorseArmSign,spinSaddlePhysicalArm,spinSaddleAxisJet,spinSaddlePositiveJet,spinPlanarSaddleChart,G,Gn,od,mul,negread]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobeLimit_arm
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobeLimit_decreasing
