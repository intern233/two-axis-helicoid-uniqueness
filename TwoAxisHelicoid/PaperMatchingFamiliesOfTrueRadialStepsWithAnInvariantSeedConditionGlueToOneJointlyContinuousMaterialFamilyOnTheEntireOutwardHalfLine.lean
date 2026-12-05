import TwoAxisHelicoid.PaperGlueRadialTimeStrips

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A recurrent admission test on a parametrised material row suffices for a
single jointly continuous lift of the entire outward half line.  Each glued
strip retains the specified geometric law with its actual starting row. -/
theorem admissible_continuous_seed_families_with_matching_outward_advances_have_one_joint_realization_of_all_strip_laws_to_infinity
    {T M:Type*}[TopologicalSpace T][TopologicalSpace M]
    (E:ℕ→C(T,M)→Prop)(K:ℕ→C(T,M)→C(unitInterval×T,M)→Prop)
    (base:C(T,M))(initial:E 0 base)
    (step:∀j row,E j row→∃G:C(unitInterval×T,M),(∀y,G (0,y)=row y) ∧ K j row G ∧
      E (j+1) ⟨fun y=>G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id)⟩):
    ∃F:C(Ici (0:ℝ)×T,M),(∀y,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,y)=base y) ∧
      ∀j:ℕ,∃row:C(T,M),∃G:C(unitInterval×T,M),E j row ∧ K j row G ∧
        (∀y,G (0,y)=row y) ∧ ∀(t:unitInterval)(y:T),
          F (⟨(j:ℝ)+(t:ℝ),add_nonneg j.cast_nonneg t.2.1⟩,y)=G (t,y) := by
  let B(j:ℕ):= {row:C(T,M)//E j row}
  let lift(j:ℕ)(b:B j):C(unitInterval×T,M):=(step j b.val b.property).choose
  have law(j:ℕ)(b:B j):=(step j b.val b.property).choose_spec
  let next(j:ℕ)(b:B j):B (j+1):=
    ⟨⟨fun y=>lift j b (1,y),(lift j b).continuous.comp (continuous_const.prodMk continuous_id)⟩,(law j b).2.2⟩
  let row:(j:ℕ)→B j:=Nat.rec ⟨base,initial⟩ next
  let γ(j:ℕ):C(unitInterval×T,M):=lift j (row j)
  have seam(j:ℕ)(y:T):γ j (1,y)=γ (j+1) (0,y):=((law (j+1) (row (j+1))).1 y).symm
  obtain ⟨F,glue⟩:=glue_continuous_halfline_strips γ seam
  refine ⟨F,?_,fun j=>⟨(row j).val,γ j,(row j).property,(law j (row j)).2.1,(law j (row j)).1,glue j⟩⟩
  intro y
  have atZero:=glue 0 0 y
  apply Eq.trans (b:=γ 0 (0,y)) _ ((law 0 (row 0)).1 y)
  simpa only [Nat.cast_zero,show ((0:unitInterval):ℝ)=0 from rfl,add_zero] using atZero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.admissible_continuous_seed_families_with_matching_outward_advances_have_one_joint_realization_of_all_strip_laws_to_infinity
