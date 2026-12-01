import TwoAxisHelicoid.ClosedSetArcTransition
import TwoAxisHelicoid.Vendor.Schoenflies.Concatenate
import TwoAxisHelicoid.Vendor.Schoenflies.Subarc

namespace TwoAxisHelicoid
open Set Filter Topology unitInterval
open scoped Topology

/-- Two disjoint arms from one center, joined away from the center by
an actual simple arc, contain a Jordan loop. Near the center this loop
agrees with the original two arms. The connecting subarc and the two
initial subarms are constructed by first and last visits. -/
theorem jordan_loop_of_joined_arms
    {A B P : Set Schoenflies.Plane} {z a b : Schoenflies.Plane}
    (armA : Schoenflies.IsArcBetween A z a) (armB : Schoenflies.IsArcBetween B z b)
    (meet : ∀ q∈A, q∈B → q=z)
    (joining : Schoenflies.IsArcBetween P a b) (away : z∉P) :
    ∃ C : Set Schoenflies.Plane, Schoenflies.IsJordanCurve C ∧ z∈C ∧
      C⊆(A∪B)∪P ∧ ∃ U∈𝓝 z, ∀ q∈U, q∈C ↔ q∈A∪B := by
  have closedA := armA.isArc.isClosed
  have closedB := armB.isArc.isClosed
  have closedP := joining.isArc.isClosed
  have disjoint : Disjoint (P∩A) (P∩B) := by
    apply Set.disjoint_left.mpr
    intro q qa qb
    exact away ((meet q qa.2 qb.2) ▸ qa.1)
  obtain ⟨f,cf,fi,fp,f0,f1⟩ := joining
  let γ : Icc (0:ℝ) 1 → Schoenflies.Plane := fun t => f t
  have cg : Continuous γ := continuousOn_iff_continuous_domRestrict.mp cf
  have first : γ ⟨0,Schoenflies.zero_mem_I⟩∈P∩A := by
    change f 0∈P∩A
    exact ⟨fp ▸ mem_image_of_mem f Schoenflies.zero_mem_I,f0.symm ▸ armA.right_mem⟩
  have last : γ ⟨1,Schoenflies.one_mem_I⟩∈P∩B := by
    change f 1∈P∩B
    exact ⟨fp ▸ mem_image_of_mem f Schoenflies.one_mem_I,f1.symm ▸ armB.right_mem⟩
  obtain ⟨s,t,st,hs,ht,avoids⟩ := continuous_interval_closed_transition cg
    (closedP.inter closedA) (closedP.inter closedB) disjoint first last
  let u := f s
  let v := f t
  let Q := f '' Icc (s:ℝ) (t:ℝ)
  have qP : Q⊆P := by
    rw [←fp]
    exact image_mono (Icc_subset_Icc s.2.1 t.2.2)
  have arcQ : Schoenflies.IsArcBetween Q u v := by
    simpa only [Q,u,v,uIcc_of_le st.le] using
      Schoenflies.isArcBetween_subarc_of_injOn_I cf fi s.2 t.2 st.ne
  have uz : u≠z := fun equal => away (equal ▸ hs.1)
  have vz : v≠z := fun equal => away (equal ▸ ht.1)
  obtain ⟨g,cg,gi,ga,g0,g1⟩ := armA
  obtain ⟨h,ch,hi,hb,h0,h1⟩ := armB
  obtain ⟨α,ha,eqa⟩ : ∃ α∈I, g α=u := by
    rw [←ga] at hs
    exact hs.2
  obtain ⟨β,hβ,eqb⟩ : ∃ β∈I, h β=v := by
    rw [←hb] at ht
    exact ht.2
  have ap : 0<α := lt_of_le_of_ne ha.1 (fun equal =>
    uz (eqa.symm.trans ((congrArg g equal.symm).trans g0)))
  have bp : 0<β := lt_of_le_of_ne hβ.1 (fun equal =>
    vz (eqb.symm.trans ((congrArg h equal.symm).trans h0)))
  let A₀ := g '' Icc 0 α
  let B₀ := h '' Icc 0 β
  have subA : A₀⊆A := ga ▸ image_mono (Icc_subset_Icc le_rfl ha.2)
  have subB : B₀⊆B := hb ▸ image_mono (Icc_subset_Icc le_rfl hβ.2)
  have arcA : Schoenflies.IsArcBetween A₀ z u := by
    simpa only [A₀,uIcc_of_le ap.le,g0,eqa] using
      Schoenflies.isArcBetween_subarc_of_injOn_I cg gi Schoenflies.zero_mem_I ha ap.ne
  have arcB : Schoenflies.IsArcBetween B₀ z v := by
    simpa only [B₀,uIcc_of_le bp.le,h0,eqb] using
      Schoenflies.isArcBetween_subarc_of_injOn_I ch hi Schoenflies.zero_mem_I hβ bp.ne
  have arcArms : Schoenflies.IsArcBetween (A₀∪B₀) u v :=
    arcA.reverse.concatenate arcB (fun q qa qb => meet q (subA qa) (subB qb))
  have onlyEnds : ∀ q∈A₀∪B₀, q∈Q → q=u ∨ q=v := by
    rintro q arm ⟨r,hr,rfl⟩
    by_cases left : r=(s:ℝ)
    · exact Or.inl (congrArg f left)
    by_cases right : r=(t:ℝ)
    · exact Or.inr (congrArg f right)
    let w : Icc (0:ℝ) 1 := ⟨r,⟨s.2.1.trans hr.1,hr.2.trans t.2.2⟩⟩
    have exclusions := avoids w (lt_of_le_of_ne hr.1 (fun equal => left equal.symm))
      (lt_of_le_of_ne hr.2 right)
    have inP : f r∈P := qP ⟨r,hr,rfl⟩
    rcases arm with arm | arm
    · exact (exclusions.1 ⟨inP,subA arm⟩).elim
    · exact (exclusions.2 ⟨inP,subB arm⟩).elim
  let C := (A₀∪B₀)∪Q
  have curve : Schoenflies.IsJordanCurve C :=
    Schoenflies.IsJordanCurve.of_two_arcs arcArms arcQ.reverse onlyEnds
  let tailA := g '' Icc α 1
  let tailB := h '' Icc β 1
  have compactTailA : IsCompact tailA := isCompact_Icc.image_of_continuousOn
    (cg.mono (Icc_subset_Icc ha.1 le_rfl))
  have compactTailB : IsCompact tailB := isCompact_Icc.image_of_continuousOn
    (ch.mono (Icc_subset_Icc hβ.1 le_rfl))
  have awayA : z∉tailA := by
    rintro ⟨r,hr,equal⟩
    have zero : r=0 := gi ⟨ha.1.trans hr.1,hr.2⟩ Schoenflies.zero_mem_I (equal.trans g0.symm)
    exact ap.not_ge (zero ▸ hr.1)
  have awayB : z∉tailB := by
    rintro ⟨r,hr,equal⟩
    have zero : r=0 := hi ⟨hβ.1.trans hr.1,hr.2⟩ Schoenflies.zero_mem_I (equal.trans h0.symm)
    exact bp.not_ge (zero ▸ hr.1)
  let U := (P∪tailA∪tailB)ᶜ
  have openU : IsOpen U := (closedP.union compactTailA.isClosed |>.union compactTailB.isClosed).isOpen_compl
  have zU : z∈U := by
    rintro ((member | member) | member)
    · exact away member
    · exact awayA member
    · exact awayB member
  refine ⟨C,curve,Or.inl (Or.inl arcA.left_mem),?_,U,openU.mem_nhds zU,?_⟩
  · rintro q ((qa | qb) | qQ)
    · exact Or.inl (Or.inl (subA qa))
    · exact Or.inl (Or.inr (subB qb))
    · exact Or.inr (qP qQ)
  · intro q qU
    constructor
    · rintro ((qa | qb) | qQ)
      · exact Or.inl (subA qa)
      · exact Or.inr (subB qb)
      · exact (qU (Or.inl (Or.inl (qP qQ)))).elim
    · intro member
      left
      rcases member with qa | qb
      · left
        rw [←ga] at qa
        obtain ⟨r,hr,rfl⟩ := qa
        refine ⟨r,⟨hr.1,?_⟩,rfl⟩
        by_contra larger
        exact qU (Or.inl (Or.inr ⟨r,⟨(lt_of_not_ge larger).le,hr.2⟩,rfl⟩))
      · right
        rw [←hb] at qb
        obtain ⟨r,hr,rfl⟩ := qb
        refine ⟨r,⟨hr.1,?_⟩,rfl⟩
        by_contra larger
        exact qU (Or.inr ⟨r,⟨(lt_of_not_ge larger).le,hr.2⟩,rfl⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.jordan_loop_of_joined_arms
