import TwoAxisHelicoid.PaperInfiniteSheetPathTransport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
theorem unbounded_material_multiplicity_from_accumulating_limit_heights
    {ι:Type*} (l:Filter ι) (h:ι→ℝ→Prop) (T:Set ℝ) {r:ℝ} (rp:0<r)
    (crowded:∀ε>0,∃t∈T,t≠0 ∧ |t|<ε)
    (approx:∀t∈T,|t|<r→∀η>0,∀ᶠ i in l,∃v:ℝ,|v-t|<η ∧ h i v):
    UnboundedHeightMultiplicity l h:=by
  classical
  intro ε ep k
  induction k generalizing ε with
  | zero => exact .of_forall (fun _=>⟨∅,by simp,by simp⟩)
  | succ k ih =>
    obtain ⟨t,ht,tn,small⟩:=crowded (min (ε/2) r) (lt_min (half_pos ep) rp)
    have tp:=abs_pos.mpr tn
    have half:|t|<ε/2:=small.trans_le (min_le_left _ _)
    filter_upwards [ih (|t|/4) (by positivity),approx t ht (small.trans_le (min_le_right _ _)) (|t|/4) (by positivity)] with i prev next
    obtain ⟨p,ct,ph⟩:=prev
    obtain ⟨v,near,vh⟩:=next
    have up:|v|≤|v-t|+|t|:=by simpa only [sub_add_cancel] using abs_add_le (v-t) t
    have lo:|t|≤|v-t|+|v|:=by simpa only [abs_sub_comm v t,sub_add_cancel] using abs_add_le (t-v) v
    have np:v∉p:=by intro hv;linarith [(ph v hv).1]
    refine ⟨insert v p,by rw [Finset.card_insert_of_notMem np,ct],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with e|old
    · exact e ▸ ⟨by linarith,vh⟩
    · exact ⟨by linarith [(ph z old).1],(ph z old).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unbounded_material_multiplicity_from_accumulating_limit_heights
