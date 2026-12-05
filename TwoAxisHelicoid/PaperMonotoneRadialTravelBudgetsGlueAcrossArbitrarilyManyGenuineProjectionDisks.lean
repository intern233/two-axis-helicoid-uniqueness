import TwoAxisHelicoid.PaperCompactProjectionPathsLiftWithArbitrarilySmallTotalHeightError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
/-- Exact increments of a monotone travel parameter telescope when local
material sections are glued. The total height error therefore depends only on
actual distance traveled, independently of the number of projection disks. -/
theorem a_monotone_travel_budget_lifts_a_compact_path_with_its_exact_accumulated_cost
    {E M:Type*}[PseudoMetricSpace E][TopologicalSpace M]
    (β:C(unitInterval,E))(a:unitInterval→ℝ)(P:M→E)(h:M→ℝ)(p:M){k ρ:ℝ}(rp:0<ρ)(start:P p=β 0)
    (sectionAt:∀t:unitInterval,∀q:M,P q=β t→|h q-h p|≤k*(a t-a 0)→
      ∃f:unitInterval→M,ContinuousOn f (β ⁻¹' ball (β t) ρ) ∧ f t=q ∧
        ∀u:unitInterval,t≤u→dist (β u) (β t)<ρ→P (f u)=β u ∧ |h (f u)-h q|≤k*(a u-a t)):
    ∃G:C(unitInterval,M),G 0=p ∧ ∀u:unitInterval,P (G u)=β u ∧ |h (G u)-h p|≤k*(a u-a 0):=by
  classical
  let V(t:unitInterval):=β ⁻¹' ball (β t) (ρ/2)
  obtain ⟨t,t0,mon,⟨n,done⟩,sub⟩:=exists_monotone_Icc_subset_open_cover_unitInterval
    (c:=V) (fun _=>β.continuous.isOpen_preimage _ isOpen_ball)
    (fun s _=>mem_iUnion.mpr ⟨s,mem_ball_self (half_pos rp)⟩)
  have close(i:ℕ)(s:unitInterval)(hs:s∈Icc (t i) (t (i+1))):dist (β s) (β (t i))<ρ:=by
    obtain ⟨c,inc⟩:=sub i
    have first:dist (β (t i)) (β c)<ρ/2:=inc ⟨le_rfl,mon (Nat.le_succ i)⟩
    have second:dist (β s) (β c)<ρ/2:=inc hs
    exact (dist_triangle (β s) (β c) (β (t i))).trans_lt (by rw [dist_comm (β c)];linarith)
  have stage(i:ℕ):∃g:C(unitInterval,M),g 0=p ∧ ∀s≤t i,P (g s)=β s ∧ |h (g s)-h p|≤k*(a s-a 0):=by
    induction i with
    | zero =>
      refine ⟨ContinuousMap.const _ p,rfl,?_⟩
      intro s hs
      have eq:s=0:=le_antisymm (t0 ▸ hs) bot_le
      subst s;simpa only [ContinuousMap.const_apply,sub_self,abs_zero,mul_zero,le_refl,and_true] using start
    | succ i ih =>
      obtain ⟨g,gzero,prior⟩:=ih
      let y:=g (t i)
      obtain ⟨yp,yb⟩:=prior (t i) le_rfl
      obtain ⟨f,cf,center,step⟩:=sectionAt (t i) y yp yb
      let clip(s:unitInterval):=max (t i) (min s (t (i+1)))
      have inc(s:unitInterval):clip s∈Icc (t i) (t (i+1)):=⟨le_max_left _ _,max_le (mon (Nat.le_succ i)) (min_le_right _ _)⟩
      have cc:Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
      have comp:Continuous (f ∘ clip):=cf.comp_continuous cc (fun s=>close i _ (inc s))
      let G(s:unitInterval):=if s≤t i then g s else f (clip s)
      have cg:Continuous G:=g.continuous.if_le comp continuous_id continuous_const (by
        intro s e;change s=t i at e;subst s
        change y=f (max (t i) (min (t i) (t (i+1))))
        rw [min_eq_left (mon (Nat.le_succ i)),max_self,center])
      refine ⟨⟨G,cg⟩,(ite_eq_left (show (0:unitInterval)≤t i from bot_le)).trans gzero,?_⟩
      intro s hs
      change P (G s)=β s ∧ |h (G s)-h p|≤k*(a s-a 0)
      by_cases early:s≤t i
      · rw [show G s=g s from ite_eq_left early];exact prior s early
      · have time:clip s=s:=by dsimp [clip];rw [min_eq_left hs,max_eq_right (not_le.mp early).le]
        rw [show G s=f (clip s) from ite_eq_right early,time]
        obtain ⟨a1,b⟩:=step s (not_le.mp early).le (close i s ⟨(not_le.mp early).le,hs⟩)
        refine ⟨a1,?_⟩
        have tr:=abs_sub_le (h (f s)) (h y) (h p)
        change |h y-h p|≤k*(a (t i)-a 0) at yb
        linarith only [tr,b,yb,show k*(a s-a (t i))+k*(a (t i)-a 0)=k*(a s-a 0) by ring]
  obtain ⟨g,g0,good⟩:=stage n
  exact ⟨g,g0,fun s=>good s (by rw [done n le_rfl];exact le_top)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_monotone_travel_budget_lifts_a_compact_path_with_its_exact_accumulated_cost
