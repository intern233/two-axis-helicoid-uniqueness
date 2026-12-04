import TwoAxisHelicoid.PaperGlueRadialTimeStrips
import TwoAxisHelicoid.PaperCutLeafLogarithm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter Complex
open scoped Topology

/-- Successive local angular arcs starting at any point continue for
all positive time. The logarithmic radial changes add exactly while
the angular velocity stays fixed. -/
theorem continue_positive_angular_log_arcs {M:Type*}[TopologicalSpace M](P:M→ℂ)(b:ℝ)
    (step:∀y:M,∃γ:C(unitInterval,ℝ×M),γ 0=(0,y) ∧
      ∀t:unitInterval,P (γ t).2=Complex.exp ((((γ t).1):ℂ)+((b*(t:ℝ):ℝ):ℂ)*I)*P y)
    (y:M):∃F:C(Ici (0:ℝ),ℝ×M),F ⟨0,by simp⟩=(0,y) ∧
      ∀t:Ici (0:ℝ),P (F t).2=Complex.exp ((((F t).1):ℂ)+((b*(t:ℝ):ℝ):ℂ)*I)*P y:=by
  choose γ γ0 γp using step
  let f(q:ℝ×M):ℝ×M:=(q.1+(γ q.2 1).1,(γ q.2 1).2)
  let q(n:ℕ):ℝ×M:=f^[n] (0,y)
  have q0:q 0=(0,y):=rfl
  have qs(n:ℕ):q (n+1)=f (q n):=Function.iterate_succ_apply' f n _
  let H(n:ℕ):C(unitInterval×Unit,ℝ×M):=⟨fun z=>((q n).1+(γ (q n).2 z.1).1,(γ (q n).2 z.1).2),
    (continuous_const.add (continuous_fst.comp ((γ _).continuous.comp continuous_fst))).prodMk
      (continuous_snd.comp ((γ _).continuous.comp continuous_fst))⟩
  have at0(n:ℕ):(H n) (0,())=q n:=by
    change ((q n).1+(γ (q n).2 0).1,(γ (q n).2 0).2)=q n
    rw [γ0];simp
  have at1(n:ℕ):H n (1,())=q (n+1):=(qs n).symm
  obtain ⟨G,gg⟩:=glue_continuous_halfline_strips H (fun n v=>by cases v;rw [at1,at0])
  let F:C(Ici (0:ℝ),ℝ×M):=⟨fun t=>G (t,()),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have ev(n:ℕ)(t:unitInterval):F ⟨(n:ℝ)+(t:ℝ),add_nonneg n.cast_nonneg t.2.1⟩=H n (t,()):=gg n t ()
  have expadd(n:ℕ)(t:unitInterval)(d r:ℝ):
      Complex.exp ((d:ℂ)+((b*(t:ℝ):ℝ):ℂ)*I)*Complex.exp ((r:ℂ)+((b*(n:ℝ):ℝ):ℂ)*I)=
      Complex.exp (((r+d:ℝ):ℂ)+((b*((n:ℝ)+(t:ℝ)):ℝ):ℂ)*I):=by
    rw [←Complex.exp_add];congr 1;push_cast;ring
  have pq(n:ℕ):P (q n).2=Complex.exp ((((q n).1):ℂ)+((b*(n:ℝ):ℝ):ℂ)*I)*P y:=by
    induction n with
    | zero=>simp [q0]
    | succ n ih=>
      rw [qs]
      change P (γ (q n).2 1).2=Complex.exp ((((q n).1+(γ (q n).2 1).1:ℝ):ℂ)+_)*_
      rw [γp,ih,←mul_assoc,expadd]
      simp
  refine ⟨F,?_,?_⟩
  · simpa [at0,q0] using ev 0 0
  · intro t
    let n:=⌊(t:ℝ)⌋₊
    have lo:(n:ℝ)≤(t:ℝ):=Nat.floor_le t.2
    have hi:(t:ℝ)<(n:ℝ)+1:=Nat.lt_floor_add_one _
    let v:unitInterval:=⟨(t:ℝ)-n,sub_nonneg.mpr lo,by linarith⟩
    have te:t=⟨(n:ℝ)+(v:ℝ),add_nonneg n.cast_nonneg v.2.1⟩:=Subtype.ext (by dsimp [v];ring)
    rw [te,ev]
    change P (γ (q n).2 v).2=Complex.exp ((((q n).1+(γ (q n).2 v).1:ℝ):ℂ)+_)*P y
    rw [γp,pq,←mul_assoc,expadd]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continue_positive_angular_log_arcs
