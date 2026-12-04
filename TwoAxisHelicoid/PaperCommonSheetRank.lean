import TwoAxisHelicoid.PaperHeightRankTranslation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

/-- A common physical height rank for many partial returns. Once all
intervening sheets are counted, every return translates this same ordering.
Restriction to the reference window costs no intervening sheets. -/
theorem common_height_rank_for_ordered_returns {W:Type*} (S:Set ℝ) {a b:ℝ}
    (finite:(S∩Icc a b).Finite) (R:W→ℝ→ℝ→Prop)
    (inside:∀ w x y,R w x y → x∈S∩Icc a b ∧ y∈S∩Icc a b)
    (unique:∀ w x y z,R w x y → R w x z → y=z)
    (order:∀ w x y z t,R w x y → R w z t → x<z → y<t)
    (count:∀ w x y z t,R w x y → R w z t → x<z →
      Nat.card (S∩Icc x z:Set ℝ)=Nat.card (S∩Icc y t:Set ℝ)) :
    ∃ rank:ℝ→ℤ,StrictMonoOn rank (S∩Icc a b) ∧ ∀ w,∃ d:ℤ,
      ∀ x y,R w x y → rank y=rank x+d := by
  classical
  let F:=finite.toFinset
  have fe:(↑F:Set ℝ)=S∩Icc a b:=finite.coe_toFinset
  have strip {x z:ℝ} (hx:x∈Icc a b) (hz:z∈Icc a b):
      (↑F∩Icc x z:Set ℝ)=S∩Icc x z := by
    rw [fe]
    ext t
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hx.1.trans h.2.1,h.2.2.trans hz.2⟩,h.2⟩⟩
  refine ⟨fun t=>((F.filter (·≤t)).card:ℤ),fe ▸ integer_height_rank_strict F,?_⟩
  intro w
  apply finite_height_return_is_translation F (R w)
  · intro x y h
    have a:=inside w x y h
    exact ⟨finite.mem_toFinset.mpr a.1,finite.mem_toFinset.mpr a.2⟩
  · exact unique w
  · exact order w
  · intro x y z t h k lt
    have l:=inside w x y h
    have r:=inside w z t k
    rw [strip l.1.2 r.1.2,strip l.2.2 r.2.2]
    exact count w x y z t h k lt

/-- Two different orders of composing partial transports have the same
endpoint whenever the four physical lifts stay in the ranked window. -/
theorem integer_translation_square_closes {S:Set ℝ} {rank:ℝ→ℤ} (inj:InjOn rank S)
    {R T:ℝ→ℝ→Prop} {d e:ℤ} (r:∀ x y,R x y → rank y=rank x+d)
    (t:∀ x y,T x y → rank y=rank x+e) {x p q y z:ℝ} (hy:y∈S) (hz:z∈S)
    (xp:R x p) (py:T p y) (xq:T x q) (qz:R q z) : y=z := by
  apply inj hy hz
  rw [t _ _ py,r _ _ xp,r _ _ qz,t _ _ xq]
  abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.common_height_rank_for_ordered_returns
#print axioms TwoAxisHelicoid.Paper.integer_translation_square_closes
