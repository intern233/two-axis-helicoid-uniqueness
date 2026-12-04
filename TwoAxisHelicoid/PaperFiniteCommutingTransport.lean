import TwoAxisHelicoid.PaperFiniteMaterialWords

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology unitInterval

/-- Realization of every word in a finite radius of an abelian integer
action by actual small tracks, uniformly in the starting material seed.
The translations can depend on the surface index. -/
theorem finite_ranked_material_transport {ι J:Type*} [Finite ι] {l:Filter J}
    (S:J→Set ℝ) (P:J→ι→C(unitInterval,ℝ)→Prop)
    (endS:∀j i g,P j i g → g 1∈S j)
    (one:∀ i,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
        ∃ g:C(unitInterval,ℝ),g 0=b ∧ P j i g ∧ ∀t,|g t|<ε)
    {r:ℝ} (rp:0<r)
    (ranks:∀ᶠ j in l,∃ R:ℝ→ℤ,StrictMonoOn R (S j∩Icc (-r) r) ∧ ∃ D:ι→ℤ,
      ∀ i g,P j i g → (∀t,|g t|<r) → R (g 1)=R (g 0)+D i) :
    ∀ N:ℕ,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∃ R:ℝ→ℤ,∃ D:ι→ℤ,
      ∀ b∈S j,|b|<d → ∃ E:({w:List ι // w.length≤N}→ℝ),
        (∀ w,E w∈S j ∧ |E w|<ε ∧ MaterialWord (P j) ε w.1 b (E w) ∧ R (E w)=R b+(w.1.map D).sum) ∧
        ∀ u v,(u.1.map D).sum=(v.1.map D).sum → E u=E v := by
  intro N ε ep
  let δ:=min ε r
  obtain ⟨d,dp,all⟩:=finite_material_words_lift S P endS one N δ (lt_min ep rp)
  refine ⟨d,dp,?_⟩
  filter_upwards [ranks,all] with j ranks lifts
  obtain ⟨R,strict,D,shift⟩:=ranks
  refine ⟨R,D,?_⟩
  intro b hb bs
  choose E es small tracks using fun (w:{v:List ι // v.length≤N})=>lifts b hb bs w.val w.2
  have rank (w:{v:List ι // v.length≤N}):R (E w)=R b+(w.val.map D).sum:=
    ((tracks w).mono (min_le_right _ _)).rank_sum R D shift
  refine ⟨E,fun w=>⟨es w,(small w).trans_le (min_le_left _ _),(tracks w).mono (min_le_left _ _),rank w⟩,?_⟩
  intro u v eq
  have window (w:{v:List ι // v.length≤N}):E w∈S j∩Icc (-r) r:=
    ⟨es w,abs_le.mp ((small w).trans_le (min_le_right _ _)).le⟩
  apply strict.injOn (window u) (window v)
  rw [rank u,rank v,eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_ranked_material_transport
