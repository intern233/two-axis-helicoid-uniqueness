import TwoAxisHelicoid.PaperCompactProjectionPathsLiftWithArbitrarilySmallTotalHeightError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
universe u v
/-- Propagate upper bounds for nonnegative heights along a fixed subdivision. -/
theorem a_fixed_subdivision_of_one_base_path_propagates_one_sided_multiplicative_height_bounds_on_every_continuous_local_lift
    {E:Type v}[PseudoMetricSpace E](β:C(unitInterval,E)){ρ:ℝ}(rp:0<ρ):
    ∃n:ℕ,0<n ∧ ∀{M:Type u}[TopologicalSpace M](rel:unitInterval→M→Prop)(h:M→ℝ)(p:M){A:ℝ},1≤A→0≤h p→ rel 0 p→
      (∀t:unitInterval,∀q:M,rel t q→h q≤A^n*h p→
        ∃f:unitInterval→M,ContinuousOn f (β ⁻¹' ball (β t) ρ) ∧ f t=q ∧
        ∀s,dist (β s) (β t)<ρ→ rel s (f s) ∧ h (f s)≤A*h q)→
      ∃γ:C(unitInterval,M),γ 0=p ∧ ∀t:unitInterval,rel t (γ t) ∧ h (γ t)≤A^n*h p:=by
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
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro M _ rel h p A a1 hp start sections
  have growth(i j:ℕ)(ij:i≤j):A^i*h p≤A^j*h p:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 ij) hp
  have stage(i:ℕ)(hi:i≤n):∃g:C(unitInterval,M),g 0=p ∧ ∀s≤t i,
      rel s (g s) ∧ h (g s)≤A^i*h p:=by
    induction i with
    | zero =>
      refine ⟨ContinuousMap.const _ p,rfl,?_⟩
      intro s hs
      have z:s=0:=le_antisymm (t0 ▸ hs) bot_le
      subst s;simpa only [ContinuousMap.const_apply,pow_zero,one_mul,le_refl,and_true] using start
    | succ i ih =>
      obtain ⟨g,gzero,prior⟩:=ih (Nat.le_of_succ_le hi)
      let y:=g (t i)
      obtain ⟨yp,yb⟩:=prior (t i) le_rfl
      obtain ⟨f,cf,center,step⟩:=sections (t i) y yp (yb.trans (growth i (n+1) (by omega)))
      let clipping(s:unitInterval):=max (t i) (min s (t (i+1)))
      have inc(s:unitInterval):clipping s∈Icc (t i) (t (i+1)):=⟨le_max_left _ _,max_le (mon (Nat.le_succ i)) (min_le_right _ _)⟩
      have cc:Continuous clipping:=continuous_const.max (continuous_id.min continuous_const)
      have comp:Continuous (f ∘ clipping):=cf.comp_continuous cc (fun s=>close i _ (inc s))
      let newg(s:unitInterval):=if s≤t i then g s else f (clipping s)
      have continuousG:Continuous newg:=g.continuous.if_le comp continuous_id continuous_const (by
        intro s e;change s=t i at e;subst s
        change y=f (max (t i) (min (t i) (t (i+1))))
        rw [min_eq_left (mon (Nat.le_succ i)),max_self,center])
      refine ⟨⟨newg,continuousG⟩,(ite_eq_left (show (0:unitInterval)≤t i from bot_le)).trans gzero,?_⟩
      intro s hs
      change rel s (newg s) ∧ h (newg s)≤_
      by_cases early:s≤t i
      · rw [show newg s=g s from ite_eq_left early]
        obtain ⟨a,b⟩:=prior s early
        refine ⟨a,b.trans (growth i (i+1) (Nat.le_succ i))⟩
      · have time:clipping s=s:=by dsimp [clipping];rw [min_eq_left hs,max_eq_right (not_le.mp early).le]
        rw [show newg s=f (clipping s) from ite_eq_right early,time]
        obtain ⟨a,b⟩:=step s (close i s ⟨(not_le.mp early).le,hs⟩)
        refine ⟨a,?_⟩
        have bound:=mul_le_mul_of_nonneg_left yb (zero_le_one.trans a1)
        simpa only [pow_succ',mul_assoc] using b.trans bound
  obtain ⟨g,startG,good⟩:=stage n le_rfl
  refine ⟨g,startG,?_⟩
  intro s
  obtain ⟨a,b⟩:=good s (by rw [done' n le_rfl];exact le_top)
  exact ⟨a,b.trans (growth n (n+1) (Nat.le_succ n))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_subdivision_of_one_base_path_propagates_one_sided_multiplicative_height_bounds_on_every_continuous_local_lift
