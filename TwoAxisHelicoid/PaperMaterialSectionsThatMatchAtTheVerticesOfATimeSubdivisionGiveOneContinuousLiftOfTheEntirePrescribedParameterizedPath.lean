import TwoAxisHelicoid.PaperFiniteContinuationOfPrescribedMaterialSectionsAtASingleFilterKeepsEverySharedVertexOnTheSameOriginalSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped unitInterval
/-- Gluing preserves the original time parametrization, and any pointwise
relation between time and lifted material, including an exact projection. -/
theorem continuous_sections_on_finitely_many_consecutive_time_intervals_glue_to_one_lift_of_the_entire_parameterized_path
    {M:Type*}[TopologicalSpace M](t:ℕ→I)(t0:t 0=0)(mono:Monotone t)(N:ℕ)(Np:0<N)(tN:t N=1)
    (G:ℕ→I→M)(Law:I→M→Prop)
    (step:∀j<N,ContinuousOn (G j) (Icc (t j) (t (j+1))) ∧
      (∀u∈Icc (t j) (t (j+1)),Law u (G j u)) ∧ G j (t (j+1))=G (j+1) (t (j+1))):
    ∃f:I→M,Continuous f ∧ f 0=G 0 0 ∧ f 1=G N 1 ∧ ∀u,Law u (f u) := by
  classical
  have build(j:ℕ)(jn:j≤N):∃f:I→M,ContinuousOn f (Iic (t j)) ∧ f 0=G 0 0 ∧
      f (t j)=G j (t j) ∧ ∀u≤t j,Law u (f u):=by
    induction j with
    | zero =>
      refine ⟨fun _=>G 0 0,continuousOn_const,rfl,by rw [t0],?_⟩
      intro u hu
      have eq:u=0:=le_antisymm (hu.trans_eq t0) bot_le
      subst u
      exact (step 0 Np).2.1 0 ⟨t0.le,bot_le⟩
    | succ j ih =>
      obtain ⟨f,cf,start,terminal,law⟩:=ih (by omega)
      obtain ⟨cg,newlaw,glue⟩:=step j (by omega)
      let F:=fun u:I=>if u≤t j then f u else G j u
      have left(u:I)(hu:u≤t j):F u=f u:=by simp [F,hu]
      have right(u:I)(hu:u∈Icc (t j) (t (j+1))):F u=G j u:=by
        by_cases h:u≤t j
        · have eq:u=t j:=le_antisymm h hu.1
          subst u
          exact (left _ le_rfl).trans terminal
        · simp [F,h]
      have cover:Iic (t j)∪Icc (t j) (t (j+1))=Iic (t (j+1)):=by
        ext u
        constructor
        · rintro (h|h)
          · exact h.trans (mono (Nat.le_succ _))
          · exact h.2
        · intro h
          rcases le_total u (t j) with h'|h'
          · exact Or.inl h'
          · exact Or.inr ⟨h',h⟩
      have C:ContinuousOn F (Iic (t (j+1))):=by
        rw [←cover]
        exact (cf.congr left).union_of_isClosed (cg.congr right) isClosed_Iic isClosed_Icc
      refine ⟨F,C,(left _ bot_le).trans start,(right _ ⟨mono (Nat.le_succ _),le_rfl⟩).trans glue,?_⟩
      intro u hu
      rcases le_total u (t j) with h|h
      · rw [left u h];exact law u h
      · rw [right u ⟨h,hu⟩];exact newlaw u ⟨h,hu⟩
  obtain ⟨f,cf,start,terminal,law⟩:=build N le_rfl
  rw [tN] at cf terminal law
  have all:Iic (1:I)=univ:=eq_univ_of_forall fun u=>(show u≤1 from le_top)
  rw [all,continuousOn_univ] at cf
  exact ⟨f,cf,start,terminal,fun u=>law u le_top⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_sections_on_finitely_many_consecutive_time_intervals_glue_to_one_lift_of_the_entire_parameterized_path
