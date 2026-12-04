import TwoAxisHelicoid.PaperFiniteMaterialWords

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology unitInterval

theorem MaterialWord.split_append {ι:Type*} {P:ι→C(unitInterval,ℝ)→Prop} {ε:ℝ}
    {u v:List ι} {b z:ℝ} (h:MaterialWord P ε (u++v) b z) :
    ∃ c:ℝ,MaterialWord P ε u b c ∧ MaterialWord P ε v c z := by
  induction u generalizing b with
  | nil => exact ⟨b,.nil b,h⟩
  | cons i u ih =>
    cases h with
    | cons g ok small rest =>
      obtain ⟨c,left,right⟩:=ih rest
      exact ⟨c,.cons g ok small left,right⟩

theorem MaterialWord.single_track {ι:Type*} {P:ι→C(unitInterval,ℝ)→Prop} {ε:ℝ}
    {i:ι} {b z:ℝ} (h:MaterialWord P ε [i] b z) :
    ∃ g:C(unitInterval,ℝ),g 0=b ∧ g 1=z ∧ P i g ∧ ∀ t,|g t|<ε := by
  cases h with
  | cons g ok small tail =>
    cases tail
    exact ⟨g,rfl,rfl,ok,small⟩

theorem MaterialWord.endpoint_in_window {ι:Type*} {P:ι→C(unitInterval,ℝ)→Prop} {ε:ℝ} {S:Set ℝ}
    (ends:∀i g,P i g → g 1∈S) {w:List ι} {b z:ℝ} (h:MaterialWord P ε w b z)
    (start:b∈S) (bs:|b|<ε): z∈S ∧ |z|<ε := by
  induction h with
  | nil b =>exact ⟨start,bs⟩
  | cons g ok small _ ih =>exact ih (ends _ g ok) (small 1)

def integerWordWindow {ι:Type*} (d:ι→ℤ) (N:ℕ):Set ℤ:={s|∃ w:List ι,w.length≤N ∧ (w.map d).sum=s}

theorem integerWordWindow_mono {ι:Type*} (d:ι→ℤ) {N M:ℕ} (le:N≤M):integerWordWindow d N⊆integerWordWindow d M:=by
  rintro s ⟨w,hw,eq⟩
  exact ⟨w,hw.trans le,eq⟩

theorem integerWordWindow_next {ι:Type*} (d:ι→ℤ) {N:ℕ} {s:ℤ} (hs:s∈integerWordWindow d N) (i:ι):
    s+d i∈integerWordWindow d (N+1) := by
  obtain ⟨w,hw,eq⟩:=hs
  exact ⟨w++[i],by simp [hw],by simp [eq]⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialWord.split_append
#print axioms TwoAxisHelicoid.Paper.MaterialWord.endpoint_in_window
