import TwoAxisHelicoid.PaperAxialHalfturnArcs
import TwoAxisHelicoid.PaperContinueOrderedHalfturns

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The half-circle lifts join to a single infinite spiral. Its heights
converge uniformly to zero along consecutive half-turns and agree exactly
at seams. The direction of rotation is selected from the first lift. -/
theorem separated_halfturn_lifts_form_infinite_spiral {Λ:Set E3} {m:E3} (R:ℝ)
    (unit:‖m‖=1) (fixed:halfTurnY_E3 m=m) (disj:Disjoint Λ (halfTurnY_E3 '' Λ))
    (closed:∀ y∈closure Λ,0 < inner ℝ y m → y∈Λ)
    (base:∀ b:Bool,inner ℝ (axialHalfturnArc R b false 0) m=0)
    (start:∀ e:ℝ,0<e → ∃ h:C(unitInterval,ℝ),∀ t,0<h t ∧ h t<e ∧ axialHalfturnArc R false false t+h t • m∈Λ)
    (lifting:∀ i:Bool×Bool,∃ C δ:ℝ,1≤C ∧ 0<δ ∧
      ∀ u:ℝ,axialHalfturnArc R i.1 i.2 0+u • m∈Λ → C*u<δ →
        ∃ h:C(unitInterval,ℝ),h 0=u ∧ ∀ t,0<h t ∧ h t≤C*u ∧ axialHalfturnArc R i.1 i.2 t+h t • m∈Λ) :
    ∀ ε:ℝ,0<ε → ∃ (b:Bool) (F:ℕ→C(unitInterval,ℝ)),
      (∀ n,F (n+1) 0=F n 1) ∧ StrictAnti (fun n=>F n 0) ∧
      (∀ n t,0<F n t ∧ F n t<ε ∧ axialHalfturnArc R b n.bodd t+F n t • m∈Λ) ∧
      ∀ e:ℝ,0<e → ∀ᶠ n in atTop,∀ t,F n t<e := by
  classical
  choose G D c1 dp lifts using lifting
  obtain ⟨im,_,maximal⟩:=Finset.univ.exists_max_image G Finset.univ_nonempty
  obtain ⟨id,_,minimal⟩:=Finset.univ.exists_min_image D Finset.univ_nonempty
  let K:=G im
  have Kp:0<K:=zero_lt_one.trans_le (c1 im)
  have bound(i:Bool×Bool):G i≤K:=maximal i (Finset.mem_univ i)
  have below(i:Bool×Bool):D id≤D i:=minimal i (Finset.mem_univ i)
  intro ε ep
  let η:=min (D id/K) (ε/(2*K))
  have ηp:0<η:=lt_min (div_pos (dp id) Kp) (div_pos ep (by positivity))
  have Kη:K*η<ε:=by
    have hh:η*(2*K)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos Kp ηp]
  have ηε:η<ε:=lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_right (c1 im) ηp.le]:η≤K*η) Kη
  obtain ⟨h,raw⟩:=start η ηp
  have ne:h 1≠h 0:=by
    intro e
    apply Set.disjoint_left.mp disj (raw 1).2.2
    refine ⟨_,(raw 0).2.2,?_⟩
    rw [map_add,map_smul,fixed,←axialHalfturnArc_ends,e]
  obtain ⟨b,g,valid,dec⟩:∃ (b:Bool) (g:C(unitInterval,ℝ)),
      (∀ t,0<g t ∧ g t<η ∧ axialHalfturnArc R b false t+g t • m∈Λ) ∧ g 1<g 0:=by
    rcases lt_or_gt_of_ne ne with down|up
    · exact ⟨false,h,raw,down⟩
    · refine ⟨true,⟨h ∘ unitInterval.symm,h.continuous.comp unitInterval.continuous_symm⟩,?_,?_⟩
      · exact fun t=>raw (unitInterval.symm t)
      · simpa using up
  let B(n:ℕ):=axialHalfturnArc R b n.bodd
  have turn(n:ℕ)(t:unitInterval):B (n+1) t=halfTurnY_E3 (B n t):=by
    dsimp only [B]
    rw [Nat.bodd_succ,axialHalfturnArc_toggle]
  have seam(n:ℕ):B (n+1) 0=B n 1:=(turn n 0).trans (axialHalfturnArc_ends R b n.bodd).symm
  let k:=max K (η/g 0)
  have gp:0<g 0:=(valid 0).1
  have kg:k*(g 0)<ε:=by
    rcases le_total K (η/g 0) with le|ge
    · dsimp [k];rw [max_eq_right le,div_mul_cancel₀ _ gp.ne'];exact ηε
    · dsimp [k];rw [max_eq_left ge];exact (mul_lt_mul_of_pos_left (valid 0).2.1 Kp).trans Kη
  have kpos:0<k:=Kp.trans_le (le_max_left _ _)
  have initial(t:unitInterval):0<g t ∧ g t≤k*g 0 ∧ B 0 t+g t • m∈Λ:=by
    refine ⟨(valid t).1,(valid t).2.1.le.trans ?_,(valid t).2.2⟩
    exact (div_le_iff₀ gp).mp (le_max_right _ _)
  have next(n:ℕ)(u:ℝ)(up:0<u)(uη:u<η)(mem:B n 0+u • m∈Λ):
      ∃ f:C(unitInterval,ℝ),f 0=u ∧ ∀ t,0<f t ∧ f t≤k*u ∧ B n t+f t • m∈Λ:=by
    let i:Bool×Bool:=(b,n.bodd)
    have ku:u*K<D id:=(lt_div_iff₀ Kp).mp (uη.trans_le (min_le_left _ _))
    have gu:G i*u<D i:=(mul_le_mul_of_nonneg_right (bound i) up.le).trans_lt (by rw [mul_comm];exact ku.trans_le (below i))
    obtain ⟨f,f0,good⟩:=lifts i u mem gu
    refine ⟨f,f0,fun t=>⟨(good t).1,(good t).2.1.trans ?_,(good t).2.2⟩⟩
    exact mul_le_mul_of_nonneg_right ((bound i).trans (le_max_left _ _)) up.le
  obtain ⟨F,fst,join,anti,good⟩:=continue_decreasing_halfturn_lifts fixed disj B turn seam next g (valid 0).2.1 dec initial
  let z(n:ℕ):=F n 0
  have even(n:ℕ):axialHalfturnArc R b false 0+z (2*n) • m∈Λ:=by
    simpa only [B,Nat.bodd_mul,Nat.bodd_two,Bool.false_and] using (good (2*n) 0).2.2
  have odd(n:ℕ):halfTurnY_E3 (axialHalfturnArc R b false 0)+z (2*n+1) • m∈Λ:=by
    have co:axialHalfturnArc R b true 0=halfTurnY_E3 (axialHalfturnArc R b false 0):=axialHalfturnArc_toggle R b false 0
    have bo:(2*n+1).bodd=true:=by rw [Nat.bodd_succ,Nat.bodd_mul,Nat.bodd_two,Bool.false_and,Bool.not_false]
    simpa only [B,bo,co] using (good (2*n+1) 0).2.2
  have limit:=alternating_disjoint_fiber_heights_tend_to_zero unit (base b) fixed disj closed z
    (fun n=>(good n 0).1) anti.antitone even odd
  refine ⟨b,F,join,anti,fun n t=>⟨(good n t).1,?_,(good n t).2.2⟩,?_⟩
  · have zn:F n 0≤g 0:=fst ▸ anti.antitone (Nat.zero_le n)
    exact (good n t).2.1.trans_lt ((mul_le_mul_of_nonneg_left zn kpos.le).trans_lt kg)
  · intro e epos
    have kz:Tendsto (fun n=>k*z n) atTop (𝓝 0):=by simpa using limit.const_mul k
    filter_upwards [kz (gt_mem_nhds epos)] with n hn t
    exact (good n t).2.1.trans_lt hn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separated_halfturn_lifts_form_infinite_spiral
