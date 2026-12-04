import TwoAxisHelicoid.PaperSpatialTurnAngle
import TwoAxisHelicoid.PaperPeriodicallyLiftedLeafSpiral

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped RealInnerProductSpace Topology

/-- For an angularly lifted leaf closed on the positive part of the common
normal fiber, two-sided prescribed path continuation joins the low lifts
of a projected circle to a connected limiting spiral. -/
theorem spatial_low_lifts_form_infinite_turns {Λ:Set E3} {m:E3} {R:ℝ} (rp:0<R)
    (β:C(unitInterval,E3)) (loop:β 1=β 0) (P:E3→L[ℝ]ℂ) (pm:P m=0)
    (project:∀t,P (β t)=R • orientationRay (((t:ℝ):OrientationCircle)))
    (G:E3→ℝ) (cg:ContinuousOn G {v:E3 | v∈Λ ∧ P v≠0})
    (polar:∀v,v∈Λ → P v≠0 → (G v:OrientationCircle)=planeOrientationDirection (P v))
    (closed:∀u:ℝ,0<u→β 0+u • m∈closure Λ→β 0+u • m∈Λ)
    (start:∀e:ℝ,0<e→∃h:C(unitInterval,ℝ),∀t,0<h t ∧ h t<e ∧ β t+h t • m∈Λ)
    (lifting:∀ b:Bool,∃ C δ:ℝ,1≤C ∧ 0<δ ∧
      ∀u:ℝ,β (chooseTraversal b 0)+u • m∈Λ→C*u<δ→
        ∃h:C(unitInterval,ℝ),h 0=u ∧ ∀t,0<h t ∧ h t≤C*u ∧ β (chooseTraversal b t)+h t • m∈Λ) :
    ∀ε:ℝ,0<ε→∃(b:Bool) (F:ℕ→C(unitInterval,ℝ)),
      (∀n,F (n+1) 0=F n 1) ∧ StrictAnti (fun n=>F n 0) ∧
      (∀n t,0<F n t ∧ F n t<ε ∧ β (chooseTraversal b t)+F n t • m∈Λ) ∧
      ∀e:ℝ,0<e→∀ᶠ n in atTop,∀t,F n t<e := by
  classical
  let B(b:Bool):C(unitInterval,E3):=β.comp (chooseTraversal b)
  have ends0(b:Bool):B b 0=β 0:=by cases b <;> simp [B,chooseTraversal,loop]
  have ends1(b:Bool):B b 1=β 0:=by cases b <;> simp [B,chooseTraversal,loop]
  have proj(b:Bool)(t:unitInterval)(u:ℝ):
      P (B b t+u • m)=R • orientationRay (((chooseTraversal b t:unitInterval):ℝ):OrientationCircle):=by
    rw [map_add,map_smul,pm,smul_zero,add_zero]; exact project _
  have nozero(b:Bool)(t:unitInterval)(u:ℝ):P (B b t+u • m)≠0:=by
    rw [proj]; exact smul_ne_zero rp.ne' (orientationRay_ne_zero _)
  have travel (b:Bool) (h:C(unitInterval,ℝ)) (inside:∀t,B b t+h t • m∈Λ) (t:unitInterval):
      G (B b t+h t • m)=G (B b 0+h 0 • m)+traversalDegree b*(t:ℝ):=by
    let Y:C(unitInterval,E3):=⟨fun v=>B b v+h v • m,by fun_prop⟩
    exact spatial_turn_angle_change G cg P (fun v hv=>polar v hv.1 hv.2) rp b Y
      (fun v=>⟨inside v,nozero b v _⟩) (fun v=>proj b v _) t
  choose K D one dp lifts using lifting
  let H:=max (K false) (K true)
  have kbound(b:Bool):K b≤H:=by cases b <;> first | exact le_max_left _ _ | exact le_max_right _ _
  have oneH:1≤H:=(one false).trans (kbound false)
  have hp:0<H:=zero_lt_one.trans_le oneH
  let d:=min (D false) (D true)
  have db(b:Bool):d≤D b:=by cases b <;> first | exact min_le_left _ _ | exact min_le_right _ _
  have dp':0<d:=lt_min (dp false) (dp true)
  intro ε ep
  let η:=min (d/H) (ε/(2*H))
  have ηp:0<η:=lt_min (div_pos dp' hp) (div_pos ep (by positivity))
  have Hη:H*η<ε:=by
    have hh:η*(2*H)≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos hp ηp]
  have ηε:η<ε:=lt_of_le_of_lt (by nlinarith only [mul_le_mul_of_nonneg_right oneH ηp.le]:η≤H*η) Hη
  obtain ⟨h,good⟩:=start η ηp
  have ne:h 1≠h 0:=by
    intro eq
    have v:=travel false h (fun t=>(good t).2.2) 1
    rw [ends0,ends1,eq] at v
    simp [traversalDegree] at v
  obtain ⟨b,g,valid,dec⟩:∃(b:Bool)(g:C(unitInterval,ℝ)),
      (∀t,0<g t ∧ g t<η ∧ B b t+g t • m∈Λ) ∧ g 1<g 0:=by
    rcases lt_or_gt_of_ne ne with down|up
    · exact ⟨false,h,good,down⟩
    · exact ⟨true,h.comp (chooseTraversal true),fun t=>good (chooseTraversal true t),by simpa [chooseTraversal] using up⟩
  let C:=max H (η/g 0)
  have gp:0<g 0:=(valid 0).1
  have Cp:0<C:=hp.trans_le (le_max_left _ _)
  have Cg:C*g 0<ε:=by
    rcases le_total H (η/g 0) with le|ge
    · dsimp [C];rw [max_eq_right le,div_mul_cancel₀ _ gp.ne'];exact ηε
    · dsimp [C];rw [max_eq_left ge];exact (mul_lt_mul_of_pos_left (valid 0).2.1 hp).trans Hη
  let V(f:C(unitInterval,ℝ)):=∀t,0<f t ∧ f t≤C*f 0 ∧ B b t+f t • m∈Λ
  have vg:V g:=fun t=>⟨(valid t).1,(valid t).2.1.le.trans ((div_le_iff₀ gp).mp (le_max_right _ _)),(valid t).2.2⟩
  have extend(f:C(unitInterval,ℝ))(vf:V f)(small:f 1<η):∃w:C(unitInterval,ℝ),V w ∧ w 0=f 1:=by
    have kk:f 1*H<d:=(lt_div_iff₀ hp).mp (small.trans_le (min_le_left _ _))
    have ku:K b*f 1<D b:=(mul_le_mul_of_nonneg_right (kbound b) (vf 1).1.le).trans_lt
      (by rw [mul_comm];exact kk.trans_le (db b))
    have inside:B b 0+f 1 • m∈Λ:=by rw [ends0,←ends1 b];exact (vf 1).2.2
    obtain ⟨w,w0,steps⟩:=lifts b (f 1) inside ku
    refine ⟨w,fun t=>⟨(steps t).1,?_,(steps t).2.2⟩,w0⟩
    rw [w0]
    exact (steps t).2.1.trans (mul_le_mul_of_nonneg_right
      ((kbound b).trans (le_max_left _ _)) (vf 1).1.le)
  let J(t:unitInterval)(v:ℝ):=G (B b t+v • m)
  have cont(F:ℕ→C(unitInterval,ℝ))(all:∀n,V (F n))(u:ℝ)(up:0<u)
      (lim:Tendsto (fun n=>F n 0) atTop (𝓝 u)):
      Tendsto (fun n=>J 0 (F n 0)) atTop (𝓝 (J 0 u)):=by
    have space:Tendsto (fun n=>B b 0+F n 0 • m) atTop (𝓝 (B b 0+u • m)) :=
      tendsto_const_nhds.add (lim.smul tendsto_const_nhds)
    have inΛ:B b 0+u • m∈Λ:=by
      rw [ends0];apply closed u up
      rw [←ends0 b];exact mem_closure_of_tendsto space (Eventually.of_forall fun n=>(all n 0).2.2)
    exact (cg (B b 0+u • m) ⟨inΛ,nozero b 0 u⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨space,Eventually.of_forall fun n=>⟨(all n 0).2.2,nozero b 0 _⟩⟩)
  obtain ⟨F,f0,all,join,anti,lim⟩:=successive_periodic_lifts_with_real_angle V J (traversalDegree_ne_zero b)
    (fun v=>by simp [J,ends0,ends1]) (fun f vf=>travel b f fun t=>(vf t).2.2)
    (fun f vf t=>⟨(vf t).1,(vf t).2.1⟩) cont g vg (valid 0).2.1 dec extend
  refine ⟨b,F,join,anti,fun n t=>⟨(all n t).1,?_,(all n t).2.2⟩,lim⟩
  have ordered:F n 0≤g 0:=f0 ▸ anti.antitone (Nat.zero_le n)
  exact (all n t).2.1.trans_lt ((mul_le_mul_of_nonneg_left ordered Cp.le).trans_lt Cg)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spatial_low_lifts_form_infinite_turns
