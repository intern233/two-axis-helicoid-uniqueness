import TwoAxisHelicoid.PaperSpinMeasuredCircleCuts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_cut_measured_arm_pair {J:Type} (u:J→SpinEmbeddedCircle Y) (j:Bool→J) (A:Bool→ℝ→Y) {a:ℝ} (ap:0<a)
    (apart:spinEmbeddedFamilyApart u) (g:∀n,SpinMeasuredArmOn (u (j n)) (A n) a)
    (dis:Disjoint (A false '' Icc (-(3*a)) (3*a)) (A true '' Icc (-(3*a)) (3*a))) :
    ∃(cross:Bool) (P:∀n,SpinExteriorArc (A n) (A (if cross then !n else n)) a),
      (cross=true ↔ j false=j true) ∧
      Disjoint ((P false).path '' Icc 0 1) ((P true).path '' Icc 0 1) ∧
      (∀n,(P n).path '' Icc 0 1 ⊆ range (u (j n)).curve.map) ∧
      ((range (u (j false)).curve.map ∪ range (u (j true)).curve.map) \
        (A false '' Ioo (-(3*a)) (3*a) ∪ A true '' Ioo (-(3*a)) (3*a)))=
      (P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1 := by
  classical
  let V (n:Bool):=range (u (j n)).curve.map
  let S (n:Bool):=A n '' Ioo (-(3*a)) (3*a)
  let b:=3*a
  have within (n:Bool):S n⊆V n:=by
    rintro y ⟨t,ht,rfl⟩
    exact ⟨((g n).g t:OrientationCircle),(g n).hits t ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  by_cases same:j false=j true
  · have second:SpinMeasuredArmOn (u (j false)) (A true) a:=same ▸ g true
    obtain ⟨P,Q,cover,pq⟩:=spin_cut_two_measured_arcs_on_one_component (u (j false)) (A false) (A true) ap (g false) second dis
    let W (n:Bool):SpinExteriorArc (A n) (A (if true then !n else n)) a:=by cases n;exact P;exact Q
    have eqV:V true=V false:=congrArg (fun k=>range (u k).curve.map) same.symm
    refine ⟨true,W,iff_of_true rfl same,pq,?_,?_⟩
    · intro n
      have sub:(P.path '' Icc 0 1 ∪ Q.path '' Icc 0 1)⊆V false:=cover ▸ sdiff_subset
      cases n
      · exact subset_union_left.trans sub
      · change Q.path '' Icc 0 1⊆V true
        rw [eqV];exact subset_union_right.trans sub
    · change (V false∪V true) \ (S false∪S true)=_
      rw [eqV,union_self];exact cover
  · choose P hp using fun n=>spin_cut_one_measured_component (u (j n)) (A n) ap (g n)
    have pq:Disjoint (V false) (V true):=apart same
    have sub (n:Bool):(P n).path '' Icc 0 1⊆V n:= (hp n) ▸ sdiff_subset
    refine ⟨false,P,iff_of_false (by decide) same,pq.mono (sub false) (sub true),sub,?_⟩
    change (V false∪V true) \ (S false∪S true)=(P false).path '' Icc 0 1 ∪ (P true).path '' Icc 0 1
    have h₀:V false \ S false=(P false).path '' Icc 0 1:=hp false
    have h₁:V true \ S true=(P true).path '' Icc 0 1:=hp true
    rw [←h₀,←h₁]
    ext x;constructor
    · rintro ⟨h,n⟩
      rcases h with l|r
      · exact Or.inl ⟨l,fun k=>n (Or.inl k)⟩
      · exact Or.inr ⟨r,fun k=>n (Or.inr k)⟩
    · rintro (⟨l,n⟩|⟨r,n⟩)
      · exact ⟨Or.inl l,fun o=>o.elim n (fun k=>disjoint_left.mp pq l (within true k))⟩
      · exact ⟨Or.inr r,fun o=>o.elim (fun k=>disjoint_left.mp pq (within false k) r) n⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cut_measured_arm_pair
