import TwoAxisHelicoid.PaperLogQuadrantPhysicalSlope
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- The low-cone equation x=L(x+it), where L is a small perturbation of zero
in the log chart, has a unique root for every quarter angle. The root is
Lipschitz with at most twice the Lipschitz bound of L. -/
theorem unit_log_chart_cone_level_roots {L:ℂ→ℝ}{a:ℝ}(an:0≤a)(small:a≤1/2)(zero:L 0=0)
    (cont:ContinuousOn L (ball (0:ℂ) 1))
    (bound:∀z∈ball (0:ℂ) 1,∀w∈ball (0:ℂ) 1,|L z-L w|≤a*‖z-w‖):
    let J:=Icc (-(1/4):ℝ) (1/4)
    ∃F:C(J,ℝ),F ⟨0,by constructor <;> norm_num⟩=0 ∧ (∀t:J,F t∈J ∧ L ⟨F t,(t:ℝ)⟩=F t) ∧
      (∀t s:J,|F t-F s|≤2*a*|(t:ℝ)-(s:ℝ)|) ∧
      ∀t:J,∀x∈J,L ⟨x,(t:ℝ)⟩=x→x=F t:=by
  let J:=Icc (-(1/4):ℝ) (1/4)
  have absbd(x:ℝ)(hx:x∈J):|x|≤1/4:=abs_le.mpr hx
  have normbd{x t:ℝ}(hx:x∈J)(ht:t∈J):‖(⟨x,t⟩:ℂ)‖≤1/2:=by
    have h:=Complex.norm_le_abs_re_add_abs_im (⟨x,t⟩:ℂ)
    change ‖(⟨x,t⟩:ℂ)‖≤|x|+|t| at h
    linarith [absbd x hx,absbd t ht]
  have mem{x t:ℝ}(hx:x∈J)(ht:t∈J):(⟨x,t⟩:ℂ)∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr
    ((normbd hx ht).trans_lt (by norm_num))
  have lbd(x t:ℝ)(hx:x∈J)(ht:t∈J):|L ⟨x,t⟩|≤1/4:=by
    have h:=bound _ (mem hx ht) 0 (mem_ball_self zero_lt_one)
    rw [zero,sub_zero,sub_zero] at h
    exact h.trans (by nlinarith [mul_le_mul small (normbd hx ht) (norm_nonneg (⟨x,t⟩:ℂ)) (by norm_num : 0≤(1/2:ℝ))])
  have get(t:J):∃x:ℝ,x∈J ∧ L ⟨x,(t:ℝ)⟩=x:=by
    let f(x:ℝ):=L ⟨x,(t:ℝ)⟩-x
    have cm:Continuous (fun x:ℝ=>(⟨x,(t:ℝ)⟩:ℂ)):=by
      have eq:(fun x:ℝ=>(⟨x,(t:ℝ)⟩:ℂ))=fun x:ℝ=>(x:ℂ)+((t:ℝ):ℂ)*I:=by funext x;apply Complex.ext <;> simp
      rw [eq];fun_prop
    have cf:ContinuousOn f J:=(cont.comp cm.continuousOn
      (fun x hx=>mem hx t.2)).sub continuous_id.continuousOn
    have lo:(-(1/4):ℝ)∈J:=⟨le_rfl,by norm_num⟩
    have hi:(1/4:ℝ)∈J:=⟨by norm_num,le_rfl⟩
    obtain ⟨x,hx,hzero⟩:=intermediate_value_Icc' (f:=f) (by norm_num : -(1/4:ℝ)≤1/4) cf
      (show (0:ℝ)∈Icc (f (1/4)) (f (-(1/4))) from
        ⟨by dsimp [f];linarith [(abs_le.mp (lbd _ _ hi t.2)).2],by dsimp [f];linarith [(abs_le.mp (lbd _ _ lo t.2)).1]⟩)
    exact ⟨x,hx,sub_eq_zero.mp hzero⟩
  choose f fJ root using get
  have estimate(t s:J)(x y:ℝ)(hx:x∈J)(hy:y∈J)(ex:L ⟨x,(t:ℝ)⟩=x)(ey:L ⟨y,(s:ℝ)⟩=y):
      |x-y|≤2*a*|(t:ℝ)-(s:ℝ)|:=by
    have diff:=bound _ (mem hx t.2) _ (mem hy s.2)
    rw [ex,ey] at diff
    have nb:=Complex.norm_le_abs_re_add_abs_im ((⟨x,t⟩:ℂ)-(⟨y,s⟩:ℂ))
    change ‖(⟨x,t⟩:ℂ)-(⟨y,s⟩:ℂ)‖≤|x-y|+|(t:ℝ)-(s:ℝ)| at nb
    have scl:=mul_le_mul_of_nonneg_left nb an
    nlinarith [mul_le_mul_of_nonneg_right small (abs_nonneg (x-y))]
  have c(t s:J):dist (f t) (f s)≤(2*a)*dist t s:=estimate t s _ _ (fJ t) (fJ s) (root t) (root s)
  have cf:Continuous f:=(LipschitzWith.of_dist_le_mul (K:=⟨2*a,by positivity⟩) c).continuous
  have o:(0:ℝ)∈J:=by constructor <;> norm_num
  have only(t:J)(x:ℝ)(hx:x∈J)(eq:L ⟨x,(t:ℝ)⟩=x):x=f t:=by
    have close:=estimate t t x (f t) hx (fJ t) eq (root t)
    simpa only [sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] using close
  exact ⟨⟨f,cf⟩,(only ⟨0,o⟩ 0 o zero).symm,fun t=>⟨fJ t,root t⟩,
    fun t s=>estimate t s _ _ (fJ t) (fJ s) (root t) (root s),only⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_log_chart_cone_level_roots
