import TwoAxisHelicoid.PaperTwoPathCommutatorLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology unitInterval

/-- A word consists of actual continuous sheet tracks with literally
matching endpoints. The prescribed height tolerance holds along each edge. -/
inductive MaterialWord {ι:Type*} (P:ι→C(unitInterval,ℝ)→Prop) (ε:ℝ) : List ι→ℝ→ℝ→Prop where
  | nil (b:ℝ) : MaterialWord P ε [] b b
  | cons {i:ι} {v:List ι} {z:ℝ} (g:C(unitInterval,ℝ)) (lift:P i g) (small:∀t,|g t|<ε)
      (tail:MaterialWord P ε v (g 1) z) : MaterialWord P ε (i::v) (g 0) z

theorem MaterialWord.mono {ι:Type*} {P:ι→C(unitInterval,ℝ)→Prop} {ε δ:ℝ} (le:ε≤δ)
    {w:List ι} {b z:ℝ} (h:MaterialWord P ε w b z) : MaterialWord P δ w b z := by
  induction h with
  | nil b => exact .nil b
  | cons g lift small _ ih =>exact .cons g lift (fun t=>(small t).trans_le le) ih

theorem MaterialWord.rank_sum {ι:Type*} {P:ι→C(unitInterval,ℝ)→Prop} {ε:ℝ}
    (rank:ℝ→ℤ) (d:ι→ℤ) (shift:∀ i g,P i g → (∀t,|g t|<ε) → rank (g 1)=rank (g 0)+d i)
    {w:List ι} {b z:ℝ} (h:MaterialWord P ε w b z) : rank z=rank b+(w.map d).sum := by
  induction h with
  | nil b =>simp
  | cons g lift small _ ih =>rw [ih,shift _ g lift small];simp [add_assoc]

theorem finite_material_words_lift {ι J:Type*} [Finite ι] {l:Filter J}
    (S:J→Set ℝ) (P:J→ι→C(unitInterval,ℝ)→Prop)
    (endS:∀j i g,P j i g → g 1∈S j)
    (one:∀ i,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
        ∃ g:C(unitInterval,ℝ),g 0=b ∧ P j i g ∧ ∀t,|g t|<ε) :
    ∀ N:ℕ,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
      ∀ w:List ι,w.length≤N →∃ z∈S j,|z|<ε ∧ MaterialWord (P j) ε w b z := by
  classical
  intro N
  induction N with
  | zero =>
    intro ε ep
    refine ⟨ε,ep,Eventually.of_forall ?_⟩
    intro j b hb small w len
    have nil:w=[]:=List.length_eq_zero_iff.mp (by omega)
    exact nil ▸ ⟨b,hb,small,.nil b⟩
  | succ N ih =>
    intro ε ep
    obtain ⟨a,ap,more⟩:=ih ε ep
    let c:=min a ε
    have cp:0<c:=lt_min ap ep
    choose δ δp run using fun i=>one i c cp
    have pos:∀ᶠ t:ℝ in 𝓝[>] 0,(t<ε ∧ ∀i,t<δ i):=by
      have near (b:ℝ) (bp:0<b):∀ᶠ x:ℝ in 𝓝[>] 0,x<b:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds bp)
      exact (near ε ep).and (Filter.eventually_all.mpr fun i=>near (δ i) (δp i))
    have positive:∀ᶠ d:ℝ in 𝓝[>] 0,0<d:=self_mem_nhdsWithin
    obtain ⟨d,dp,de,limits⟩:=(positive.and pos).exists
    refine ⟨d,dp,?_⟩
    filter_upwards [more,Filter.eventually_all.mpr run] with j rest heads
    intro b hb small w len
    cases w with
    | nil =>exact ⟨b,hb,small.trans de,.nil b⟩
    | cons i v =>
      obtain ⟨g,g0,lg,sg⟩:=heads i b hb (small.trans (limits i))
      obtain ⟨z,hz,sz,path⟩:=rest (g 1) (endS j i g lg) ((sg 1).trans_le (min_le_left _ _)) v (by simpa using len)
      refine ⟨z,hz,sz,?_⟩
      rw [←g0]
      exact .cons g lg (fun t=>(sg t).trans_le (min_le_right _ _)) path

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_material_words_lift
#print axioms TwoAxisHelicoid.Paper.MaterialWord.rank_sum
