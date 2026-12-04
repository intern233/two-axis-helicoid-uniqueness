import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric

/-- Uniform local sheets lift any fixed compact path from every sufficiently
low prescribed point of its initial fiber, with a common multiplicative
height bound for the entire lift. -/
theorem lift_compact_path_from_every_low_start
    {M:Type*} [TopologicalSpace M] (leaf:Set M) (P:M→ℂ) (h:M→ℝ) (β:C(unitInterval,ℂ))
    {ρ δ:ℝ} (rp:0<ρ) (pos:∀ y∈leaf,0<h y)
    (sections:∀ s:unitInterval,∀ y∈leaf,P y=β s → h y<δ →
      ∃ f:ball (P y) ρ→M,Continuous f ∧ (∀ b:ball (P y) ρ,(b:ℂ)=P y → f b=y) ∧
        ∀ b:ball (P y) ρ,f b∈leaf ∧ P (f b)=b ∧ h (f b)≤8*h y) :
    ∃ C:ℝ,1≤C ∧ ∀ y0∈leaf,P y0=β 0 → C*h y0<δ →
      ∃ γ:C(unitInterval,M),γ 0=y0 ∧ ∀ s,γ s∈leaf ∧ P (γ s)=β s ∧ h (γ s)≤C*h y0 := by
  classical
  let V(s:unitInterval):=β ⁻¹' ball (β s) (ρ/2)
  obtain ⟨t,t0,mon,⟨n,done'⟩,sub⟩:=exists_monotone_Icc_subset_open_cover_unitInterval
    (c:=V) (fun _=>β.continuous.isOpen_preimage _ isOpen_ball)
    (fun s _=>mem_iUnion.mpr ⟨s,mem_ball_self (half_pos rp)⟩)
  have close(i:ℕ)(s:unitInterval)(hs:s∈Icc (t i) (t (i+1))):dist (β s) (β (t i))<ρ:=by
    obtain ⟨c,inc⟩:=sub i
    have first:dist (β (t i)) (β c)<ρ/2:=inc ⟨le_rfl,mon (Nat.le_succ i)⟩
    have second:dist (β s) (β c)<ρ/2:=inc hs
    exact (dist_triangle (β s) (β c) (β (t i))).trans_lt (by rw [dist_comm (β c)];linarith)
  refine ⟨8^n,one_le_pow₀ (by norm_num),?_⟩
  intro y0 yin yproject limit
  have maxh(i:ℕ)(hi:i≤n):8^i*h y0<δ:=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (pos _ yin).le).trans_lt limit
  have stage(i:ℕ)(hi:i≤n):∃ g:C(unitInterval,M),g 0=y0 ∧ ∀ s≤t i,
      g s∈leaf ∧ P (g s)=β s ∧ h (g s)≤8^i*h y0:=by
    induction i with
    | zero =>
      refine ⟨ContinuousMap.const unitInterval y0,rfl,?_⟩
      intro s hs
      have sz:s=0:=le_antisymm (t0 ▸ hs) bot_le
      subst s
      exact ⟨yin,yproject,by simp⟩
    | succ i ih =>
      obtain ⟨g,gzero,prior⟩:=ih (Nat.le_of_succ_le hi)
      let y:=g (t i)
      obtain ⟨yin',yproj,ybound⟩:=prior (t i) le_rfl
      have ysmall:h y<δ:=ybound.trans_lt (maxh i (Nat.le_of_succ_le hi))
      obtain ⟨f,cf,center,graph⟩:=sections (t i) y yin' yproj ysmall
      let liftTime(s:unitInterval):=max (t i) (min s (t (i+1)))
      have clip(s:unitInterval):liftTime s∈Icc (t i) (t (i+1)):=⟨le_max_left _ _,max_le (mon (Nat.le_succ i)) (min_le_right _ _)⟩
      have inBall(s:unitInterval):β (liftTime s)∈ball (P y) ρ:=by
        rw [yproj]
        exact close i _ (clip s)
      let b(s:unitInterval):ball (P y) ρ:=⟨β (liftTime s),inBall s⟩
      have cb:Continuous b:=(β.continuous.comp (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _
      let newg(s:unitInterval):=if s≤t i then g s else f (b s)
      have cont:Continuous newg:=g.continuous.if_le (cf.comp cb) continuous_id continuous_const (by
        intro s eq
        change s=t i at eq
        subst s
        apply (center _ _).symm
        change β (max (t i) (min (t i) (t (i+1))))=P y
        rw [min_eq_left (mon (Nat.le_succ i)),max_self,yproj])
      refine ⟨⟨newg,cont⟩,?_,?_⟩
      · change newg 0=y0
        exact (ite_eq_left (show (0:unitInterval)≤t i from bot_le)).trans gzero
      intro s hs
      change newg s∈leaf ∧ P (newg s)=β s ∧ h (newg s)≤_
      by_cases earlier:s≤t i
      · rw [show newg s=g s from ite_eq_left earlier]
        obtain ⟨sg,sp,sh⟩:=prior s earlier
        exact ⟨sg,sp,sh.trans (by rw [pow_succ];have p:0≤(8:ℝ)^i*h y0:=mul_nonneg (by positivity) (pos _ yin).le;nlinarith)⟩
      · rw [show newg s=f (b s) from ite_eq_right earlier]
        obtain ⟨sg,sp,sh⟩:=graph (b s)
        have time:liftTime s=s:=by dsimp [liftTime];rw [min_eq_left hs,max_eq_right (not_le.mp earlier).le]
        refine ⟨sg,?_,sh.trans ?_⟩
        · exact sp.trans (congrArg β time)
        · dsimp [y]
          rw [pow_succ]
          linarith only [mul_le_mul_of_nonneg_left ybound (by norm_num : (0:ℝ)≤8),show 8*(8^i*h y0)=8^i*8*h y0 by ring]
  obtain ⟨g,gzero,good⟩:=stage n le_rfl
  exact ⟨g,gzero,fun s=>good s (by rw [done' n le_rfl];exact le_top)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lift_compact_path_from_every_low_start
