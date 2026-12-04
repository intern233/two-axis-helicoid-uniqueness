import TwoAxisHelicoid.PaperMaterialWordSplitting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology unitInterval

/-- Each edge of the finite rank diagram is a genuine close material track
joining the chosen physical representatives, including collisions between words. -/
theorem material_rank_window_with_all_edges {ι J:Type*} [Finite ι] {l:Filter J}
    (S:J→Set ℝ) (P:J→ι→C(unitInterval,ℝ)→Prop)
    (endS:∀j i g,P j i g → g 1∈S j)
    (one:∀ i,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
        ∃ g:C(unitInterval,ℝ),g 0=b ∧ P j i g ∧ ∀t,|g t|<ε)
    {r:ℝ} (rp:0<r)
    (ranks:∀ᶠ j in l,∃ R:ℝ→ℤ,StrictMonoOn R (S j∩Icc (-r) r) ∧ ∃ D:ι→ℤ,
      ∀ i g,P j i g → (∀t,|g t|<r) → R (g 1)=R (g 0)+D i) :
    ∀ N:ℕ,∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∃ R:ℝ→ℤ,∃ D:ι→ℤ,StrictMonoOn R (S j∩Icc (-r) r) ∧
      ∀ b∈S j,|b|<d → ∃ E:ℤ→ℝ,E 0=b ∧
        (∀ s∈integerWordWindow D (N+1),E s∈S j∩Icc (-r) r ∧ |E s|<ε ∧ R (E s)=R b+s) ∧
        ∀ s∈integerWordWindow D N,∀ i,∃ g:C(unitInterval,ℝ),g 0=E s ∧ g 1=E (s+D i) ∧ P j i g ∧ ∀t,|g t|<ε := by
  classical
  intro N ε ep
  let δ:=min ε r
  have dr:δ≤r:=min_le_right _ _
  have de:δ≤ε:=min_le_left _ _
  obtain ⟨a,ap,words⟩:=finite_material_words_lift S P endS one (N+1) δ (lt_min ep rp)
  refine ⟨min a δ,lt_min ap (lt_min ep rp),?_⟩
  filter_upwards [ranks,words] with j data lifts
  obtain ⟨R,strict,D,shift⟩:=data
  refine ⟨R,D,strict,?_⟩
  intro b hb bs
  have sb:|b|<δ:=bs.trans_le (min_le_right _ _)
  have WB:b∈S j∩Icc (-r) r:=⟨hb,abs_le.mp (sb.trans_le dr).le⟩
  have get:=lifts b hb (bs.trans_le (min_le_left _ _))
  let W:=integerWordWindow D (N+1)
  choose word len displacement using fun (s:W)=>s.2
  choose endpt ins tiny tracks using fun (s:W)=>get (word s) (len s)
  let E:=fun s:ℤ=>if h:s∈W then endpt ⟨s,h⟩ else b
  have good (s:ℤ) (hs:s∈W):E s∈S j∩Icc (-r) r ∧ |E s|<ε ∧ R (E s)=R b+s := by
    simp [E,hs]
    let u:W:=⟨s,hs⟩
    exact ⟨⟨ins u,abs_le.mp ((tiny u).trans_le dr).le⟩,(tiny u).trans_le de,
      ((tracks u).mono dr).rank_sum R D shift |>.trans (congrArg (R b+·) (displacement u))⟩
  have zero:(0:ℤ)∈W:=⟨[],by simp,by simp⟩
  refine ⟨E,strict.injOn (good 0 zero).1 WB (by simpa using (good 0 zero).2.2),good,?_⟩
  rintro s ⟨u,small,ds⟩ i
  have hs:s∈W:=⟨u,by omega,ds⟩
  have hi:s+D i∈W:=integerWordWindow_next D ⟨u,small,ds⟩ i
  obtain ⟨z,iz,sz,path⟩:=get (u++[i]) (by simp [small])
  obtain ⟨c,left,right⟩:=path.split_append
  obtain ⟨g,g0,g1,ok,controlled⟩:=right.single_track
  have hc:=left.endpoint_in_window (endS j) hb sb
  have ec:c=E s:=strict.injOn ⟨hc.1,abs_le.mp (hc.2.trans_le dr).le⟩ (good s hs).1 (by
    rw [(left.mono dr).rank_sum R D shift,ds,(good s hs).2.2])
  have ez:z=E (s+D i):=strict.injOn ⟨iz,abs_le.mp (sz.trans_le dr).le⟩ (good _ hi).1 (by
    rw [(path.mono dr).rank_sum R D shift,(good _ hi).2.2];simp [ds])
  exact ⟨g,g0.trans ec,g1.trans ez,ok,fun t=>(controlled t).trans_le de⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_rank_window_with_all_edges
