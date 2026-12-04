import TwoAxisHelicoid.PaperFiniteHeightRanks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

/-- The integral rank in a bounded transverse fiber strictly orders all
its actual sheets. -/
theorem integer_height_rank_strict (F:Finset ℝ) :
    StrictMonoOn (fun x:ℝ=>((F.filter (·≤x)).card:ℤ)) (↑F:Set ℝ) := by
  classical
  intro x _ y yf xy
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro t tin
    obtain ⟨tf,le⟩:=Finset.mem_filter.mp tin
    exact Finset.mem_filter.mpr ⟨tf,le.trans xy.le⟩
  · intro eq
    have ymem:y∈F.filter (·≤y):=Finset.mem_filter.mpr ⟨yf,le_rfl⟩
    rw [←eq] at ymem
    exact xy.not_ge (Finset.mem_filter.mp ymem).2

/-- An order-preserving partial return of a collection of original sheets
that preserves all intervening sheet counts acts by one integer translation.
The return domain can have gaps in this finite reference fiber. -/
theorem finite_height_return_is_translation (F:Finset ℝ) (R:ℝ→ℝ→Prop)
    (land:∀ x y,R x y → x∈F ∧ y∈F)
    (unique:∀ x y z,R x y → R x z → y=z)
    (order:∀ x y z w,R x y → R z w → x<z → y<w)
    (count:∀ x y z w,R x y → R z w → x<z →
      Nat.card (↑F∩Icc x z:Set ℝ)=Nat.card (↑F∩Icc y w:Set ℝ)) :
    ∃ d:ℤ,∀ x y,R x y → ((F.filter (·≤y)).card:ℤ)=((F.filter (·≤x)).card:ℤ)+d := by
  classical
  let rk:=fun x:ℝ=>((F.filter (·≤x)).card:ℤ)
  have step {x y z w:ℝ} (h:R x y) (h':R z w) (lt:x<z) : rk y-rk x=rk w-rk z := by
    have ge:=order x y z w h h' lt
    have lhs:=finite_height_rank_interval F (land x y h).1 lt.le
    have rhs:=finite_height_rank_interval F (land x y h).2 ge.le
    have same:=count x y z w h h' lt
    dsimp [rk];omega
  by_cases existsHit:∃ x y,R x y
  · obtain ⟨x,y,h⟩:=existsHit
    refine ⟨rk y-rk x,?_⟩
    intro z w hh
    change rk w=rk z+(rk y-rk x)
    rcases lt_trichotomy x z with less|eq|more
    · linarith only [step h hh less]
    · subst z;rw [←unique _ _ _ h hh];ring
    · linarith only [step hh h more]
  · exact ⟨0,fun x y h=>False.elim (existsHit ⟨x,y,h⟩)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integer_height_rank_strict
#print axioms TwoAxisHelicoid.Paper.finite_height_return_is_translation
