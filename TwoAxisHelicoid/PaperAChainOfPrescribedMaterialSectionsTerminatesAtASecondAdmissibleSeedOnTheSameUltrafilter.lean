import TwoAxisHelicoid.PaperUniformlyArbitrarilyThinOneSidedMaterialSectionsOverTheSameOpenSetSupplyArbitrarilyManySimultaneousStrictlyHeightSeparatedEntireOriginalGraphs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
/-- A finite chain can be continued on the original indices when each
chart carries its prescribed seed into an admissible seed for the next
chart. At each seam the two sections are equal as material points. -/
theorem finite_continuation_of_prescribed_original_sections_keeps_an_admissible_final_seed_and_glues_at_every_material_vertex
    {ι X B M:Type*}[PseudoMetricSpace B](l:Filter ι)(A:Set X)(P:X→B)(ρ:ℝ)
    (Seed:X→ℝ→(ι→M)→Prop)(Good:ι→X→ℝ→(B→M)→Prop)
    (widen:∀y {a b:ℝ},a≤b→∀q,Seed y a q→Seed y b q)
    (relax:∀i y {a b:ℝ},a≤b→∀g,Good i y a g→Good i y b g)
    (step:∀ε>0,∃η>0,∀y∈A,∀w∈A,dist (P w) (P y)<ρ→∀q,Seed y η q →
      ∃q':ι→M,∃g:ι→B→M,Seed w ε q' ∧ (∀ᶠ i in l,g i (P y)=q i ∧ g i (P w)=q' i ∧ Good i y ε (g i)))
    (N:ℕ)(ε:ℝ)(ep:0<ε):
    ∃η>0,∀y:ℕ→X,(∀j≤N,y j∈A)→(∀j<N,dist (P (y (j+1))) (P (y j))<ρ) →
      ∀q,Seed (y 0) η q →∃q':ι→M,∃g:ι→ℕ→B→M,Seed (y N) ε q' ∧ ∀ᶠ i in l,
        g i 0 (P (y 0))=q i ∧ g i N (P (y N))=q' i ∧ ∀j<N,Good i (y j) ε (g i j) ∧
          g i j (P (y (j+1)))=g i (j+1) (P (y (j+1))) := by
  induction N with
  | zero =>
    refine ⟨ε,ep,?_⟩
    intro y _ _ q hq
    exact ⟨q,fun i _ _=>q i,hq,Eventually.of_forall fun _=>⟨rfl,rfl,by simp⟩⟩
  | succ N ih =>
    obtain ⟨a,ap,tail⟩:=ih
    obtain ⟨η,ηp,first⟩:=step (min ε a) (lt_min ep ap)
    refine ⟨η,ηp,?_⟩
    intro y ys near q mark
    obtain ⟨q',f,newq,edge⟩:=first (y 0) (ys 0 (by omega)) (y 1) (ys 1 (by omega)) (near 0 (by omega)) q mark
    obtain ⟨q'',g,finishSeed,follow⟩:=tail (fun j=>y (j+1)) (fun j hj=>ys (j+1) (by omega)) (fun j hj=>near (j+1) (by omega))
      q' (widen _ (min_le_right _ _) _ newq)
    let G (i:ι) : ℕ→B→M
          | 0 => f i
          | k+1 => g i k
    refine ⟨q'',G,finishSeed,?_⟩
    filter_upwards [edge,follow] with i ⟨start,finish,good⟩ ⟨next,terminal,chain⟩
    refine ⟨start,terminal,?_⟩
    intro j jn
    cases j with
    | zero => exact ⟨relax i _ (min_le_left _ _) _ good,finish.trans next.symm⟩
    | succ k => exact chain k (by omega)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_continuation_of_prescribed_original_sections_keeps_an_admissible_final_seed_and_glues_at_every_material_vertex
