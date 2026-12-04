import TwoAxisHelicoid.PaperSpinSaddleSlabParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

theorem spin_isolate_finite_height (D:Finset ℝ) (h:ℝ) :
    ∃r:ℝ,0<r ∧ ∀k∈D,k∈Icc (h-r) (h+r)→k=h :=by
  classical
  have nh:(↑(D.erase h):Set ℝ)ᶜ∈𝓝 h:=(D.erase h).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨d,dp,miss⟩:=Metric.mem_nhds_iff.mp nh
  refine ⟨d/2,by positivity,?_⟩
  intro k kd ht
  by_contra ne
  have inside:k∈ball h d:=by rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [ht.1,ht.2]
  exact miss inside (Finset.mem_erase.mpr ⟨ne,kd⟩)

theorem spin_propagate_across_finite_heights (P:ℝ→Prop) (D:Finset ℝ) {a b:ℝ} (ab:a≤b) (ra:a∉D) (rb:b∉D)
    (regular:∀x y:ℝ,x∈Icc a b→y∈Icc a b→x≤y→(∀h∈D,h∉Icc x y)→(P x ↔ P y))
    (critical:∀h∈D,h∈Ioo a b→∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,P (h-e) ↔ P (h+e)) :
    P a ↔ P b :=by
  classical
  let N (x y:ℝ):=(D.filter (fun h=>h∈Icc x y)).card
  have induct (n:ℕ):∀{x y:ℝ},x∈Icc a b→y∈Icc a b→x≤y→x∉D→y∉D→N x y=n→(P x ↔ P y) :=by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y xa ya xy rx ry nx
      by_cases has:∃h∈D,h∈Icc x y
      · obtain ⟨h,hd,hb⟩:=has
        have xh:x<h:=lt_of_le_of_ne hb.1 (fun eq=>rx (eq ▸ hd))
        have hy:h<y:=lt_of_le_of_ne hb.2 (fun eq=>ry (eq ▸ hd))
        obtain ⟨δ,dp,jump⟩:=critical h hd ⟨xa.1.trans_lt xh,hy.trans_le ya.2⟩
        obtain ⟨r,rp,iso⟩:=spin_isolate_finite_height D h
        let e:=min (min δ r) (min (h-x) (y-h))/2
        have dpos:0<min (min δ r) (min (h-x) (y-h)):=lt_min (lt_min dp rp) (lt_min (sub_pos.mpr xh) (sub_pos.mpr hy))
        have ep:0<e:=by dsimp [e];positivity
        have bounds:e<δ ∧ e<r ∧ x<h-e ∧ h+e<y:=by
          have l:=min_le_left (min δ r) (min (h-x) (y-h))
          have u:=min_le_right (min δ r) (min (h-x) (y-h))
          dsimp [e];refine ⟨?_,?_,?_,?_⟩ <;> linarith [min_le_left δ r,min_le_right δ r,min_le_left (h-x) (y-h),min_le_right (h-x) (y-h)]
        have zl:h-e∉D:=fun yes=>by have hh:=iso _ yes ⟨by linarith [bounds.2.1],by linarith⟩;linarith
        have zr:h+e∉D:=fun yes=>by have hh:=iso _ yes ⟨by linarith,by linarith [bounds.2.1]⟩;linarith
        have fewer {l u:ℝ} (inRange:Icc l u⊆Icc x y) (omits:h∉Icc l u):N l u<n:=by
          rw [←nx]
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨fun z hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,inRange (Finset.mem_filter.mp hz).2⟩,?_⟩
          intro eq
          have hit:h∈D.filter (fun z=>z∈Icc l u):=eq ▸ Finset.mem_filter.mpr ⟨hd,hb⟩
          exact omits (Finset.mem_filter.mp hit).2
        have left:N x (h-e)<n:=fewer (Icc_subset_Icc_right (by linarith)) (fun bad=>by linarith [bad.2])
        have right:N (h+e) y<n:=fewer (Icc_subset_Icc_left (by linarith)) (fun bad=>by linarith [bad.1])
        have lp:=ih _ left xa (show h-e∈Icc a b from ⟨xa.1.trans bounds.2.2.1.le,by linarith [ya.2]⟩) bounds.2.2.1.le rx zl rfl
        have ur:=ih _ right (show h+e∈Icc a b from ⟨by linarith [xa.1],bounds.2.2.2.le.trans ya.2⟩) ya bounds.2.2.2.le zr ry rfl
        exact lp.trans ((jump e ⟨ep,bounds.1⟩).trans ur)
      · exact regular x y xa ya xy (fun h hd hy=>has ⟨h,hd,hy⟩)
  exact induct _ (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab ra rb rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_propagate_across_finite_heights
