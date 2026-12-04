import TwoAxisHelicoid.PaperReachableRankAmplitudes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

theorem integer_word_windows_add {I : Type*} (D : I → ℤ) {s t : ℤ} {a b : ℕ}
    (hs : s∈integerWordWindow D a) (ht : t∈integerWordWindow D b) :
    s+t∈integerWordWindow D (a+b) := by
  obtain ⟨v,lv,ev⟩:=hs
  obtain ⟨w,lw,ew⟩:=ht
  exact ⟨v++w, by simpa using Nat.add_le_add lv lw, by simp [ev,ew]⟩

theorem sum_of_generators_reachable {I : Type*} [DecidableEq I] (D : I → ℤ) (T : Finset I) :
    (∑ i∈T,D i)∈integerWordWindow D T.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert i T hi ih =>
    simpa [hi,add_comm] using integerWordWindow_next D ih i

/-- Translate the cutoff by one copy of every generator. A chart overlap
can then use its original edge even when only the terminal weight is nonzero. -/
def bufferedMaterialAmplitude {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ)
    (D : I → ℤ) (s : ℤ) : ℝ :=
  physicalRankAmplitude (physicalWordRank (n:=n) D) (s-∑ i,D i)

theorem buffered_material_amplitude_estimates {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (D : I → ℤ) :
    (∑' s:ℤ, (bufferedMaterialAmplitude n D s)^2 = 1) ∧
    ∀ i, ∑' s:ℤ, (bufferedMaterialAmplitude n D s-bufferedMaterialAmplitude n D (s+D i))^2
      ≤ 2/((n:ℝ)+1) := by
  let w := physicalRankAmplitude (physicalWordRank (n:=n) D)
  let p := ∑ i,D i
  let e := Equiv.addRight (-p)
  have ew (s : ℤ) : bufferedMaterialAmplitude n D s = w (e s) := by
    change w (s-p)=w (s + -p)
    rw [sub_eq_add_neg]
  constructor
  · simpa only [ew] using (e.tsum_eq (fun s=>w s^2)).trans (physicalRankAmplitude_unit _)
  · intro i
    have eq (s : ℤ) : e (s+D i)=e s+D i := by change s+D i+ -p=s+ -p+D i; ring
    simp_rw [ew, eq]
    exact (e.tsum_eq (fun s=>(w s-w (s+D i))^2)).le.trans (physicalWordRank_folner n D i)

theorem buffered_material_amplitude_edge_reachable {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (D : I → ℤ) (s : ℤ) (i : I)
    (active : bufferedMaterialAmplitude n D s≠0 ∨ bufferedMaterialAmplitude n D (s+D i)≠0) :
    s∈integerWordWindow D (Fintype.card I*n+Fintype.card I) := by
  let T : Finset I := Finset.univ
  let p := ∑ j ∈ T,D j
  rcases active with f|g
  · have a:=physicalRankAmplitude_supported_on_words n D (s-p) f
    have b:=sum_of_generators_reachable D T
    have together:=integer_word_windows_add D a b
    change s-p+p∈integerWordWindow D (Fintype.card I*n+T.card) at together
    simpa [T] using together
  · have a:=physicalRankAmplitude_supported_on_words n D (s+D i-p) g
    have b:=sum_of_generators_reachable D (T.erase i)
    have le : (T.erase i).card≤Fintype.card I := Finset.card_le_univ _
    have all : (∑ j∈T.erase i,D j)+D i=p := Finset.sum_erase_add T D (Finset.mem_univ i)
    have h:=integer_word_windows_add D a (integerWordWindow_mono D le b)
    rwa [show (s+D i-p)+(∑ j∈T.erase i,D j)=s by omega] at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sum_of_generators_reachable
#print axioms TwoAxisHelicoid.Paper.buffered_material_amplitude_estimates
#print axioms TwoAxisHelicoid.Paper.buffered_material_amplitude_edge_reachable
