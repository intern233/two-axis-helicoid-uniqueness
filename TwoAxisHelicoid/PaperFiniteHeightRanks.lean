import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
import Mathlib.Topology.Order.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

/-- Closed hits in a compact strip are finite once each interval bounded
by distinct marked hits has finite cardinality. The edge levels themselves
are not required to intersect the surface. -/
theorem finite_closed_height_window {S:Set ℝ} (closed:IsClosed S) {a b:ℝ}
    (p:∀ x∈S∩Icc a b,∀ y∈S∩Icc a b,x<y → (S∩Icc x y).Finite) :
    (S∩Icc a b).Finite := by
  let K:=S∩Icc a b
  have compact:IsCompact K:=isCompact_Icc.inter_left closed
  rcases K.eq_empty_or_nonempty with emp|ne
  · change K.Finite;rw [emp];exact finite_empty
  obtain ⟨x,hx⟩:=compact.exists_isLeast ne
  obtain ⟨y,hy⟩:=compact.exists_isGreatest ne
  rcases (hx.2 hy.1).lt_or_eq with lt|equal
  · exact (p x hx.1 y hy.1 lt).subset (fun z hz=>⟨hz.1,hx.2 hz,hy.2 hz⟩)
  · exact (finite_singleton x).subset (fun z hz=>(hy.2 hz).trans_eq equal.symm |>.antisymm (hx.2 hz))

/-- Ranks at the ends of an inclusive interval differ by its cardinality
minus one, independently of sheets lying below the interval. -/
theorem finite_height_rank_interval (F:Finset ℝ) {x y:ℝ} (xf:x∈F) (xy:x≤y) :
    Nat.card (↑F ∩ Icc x y : Set ℝ)+(F.filter (·≤x)).card =
      (F.filter (·≤y)).card+1 := by
  classical
  let lo:=F.filter (·≤x)
  let hi:=F.filter (·≤y)
  let rangeF:=F.filter (fun t=>t∈Icc x y)
  have subs:lo⊆hi:=by
    intro t ht
    have h:=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h.1,h.2.trans xy⟩
  have parts:rangeF=insert x (hi\lo):=by
    ext t
    simp only [rangeF,hi,lo,Finset.mem_filter,mem_Icc,Finset.mem_insert,Finset.mem_sdiff]
    constructor
    · rintro ⟨hf,hxt,hty⟩
      rcases hxt.eq_or_lt with eq|lt
      · exact Or.inl eq.symm
      · exact Or.inr ⟨⟨hf,hty⟩,fun h=>lt.not_ge h.2⟩
    · rintro (rfl|⟨⟨hf,hty⟩,nl⟩)
      · exact ⟨xf,le_rfl,xy⟩
      · exact ⟨hf,le_of_lt (lt_of_not_ge (fun le=>nl ⟨hf,le⟩)),hty⟩
  have xc:x∉hi\lo:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨xf,le_rfl⟩)
  have casts:(↑rangeF:Set ℝ)=↑F∩Icc x y:=by ext t;simp [rangeF]
  rw [←casts,Nat.card_coe_set_eq,Set.ncard_coe_finset,parts,Finset.card_insert_of_notMem xc]
  change _+(lo.card)=hi.card+1
  have sum:=Finset.card_sdiff_add_card_eq_card subs
  omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_closed_height_window
#print axioms TwoAxisHelicoid.Paper.finite_height_rank_interval
