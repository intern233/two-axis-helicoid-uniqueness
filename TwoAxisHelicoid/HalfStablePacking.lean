import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Nat

/-!
# CM II Lemma 2.15: packing

Two counting steps of the proof of CM II Lemma 2.15.

* `disjoint_balls_card_le`: pairwise disjoint balls of radius `s` inside the ball of radius
  `R'` in `ℝ³` number at most `(R'/s)³` (comparison of volumes). In CM II the balls are the
  "upper half-balls" over a maximal separated family of the set `V_B`; this gives
  `ν ≤ C R³`.
* `exists_maximal_separated_finset`: if every finite separated subset of `S` has at most `K`
  points, there is a maximal one, and every point of `S` is close to one of its points. This
  is the maximal disjoint family `{B_{ρ₁}(yᵢ)}` whose doubles cover `V_B`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open MeasureTheory Metric Set

/-- **Volume packing in `ℝ³`.** -/
theorem disjoint_balls_card_le {F : Finset (EuclideanSpace ℝ (Fin 3))} {s R' : ℝ}
    (hs : 0 < s) (hR' : 0 < R')
    (disjoint : (F : Set (EuclideanSpace ℝ (Fin 3))).PairwiseDisjoint (fun c => ball c s))
    (inside : ∀ c ∈ F, ball c s ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) R') :
    (F.card : ℝ) * s ^ 3 ≤ R' ^ 3 := by
  have fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have unionMeasure : volume (⋃ c ∈ F, ball c s) = ∑ c ∈ F, volume (ball c s) :=
    measure_biUnion_finset disjoint (fun c _ => measurableSet_ball)
  have each (c : EuclideanSpace ℝ (Fin 3)) :
      volume (ball c s) = ENNReal.ofReal (s ^ 3) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [Measure.addHaar_ball_of_pos volume c hs, fin]
  have big : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) R') = ENNReal.ofReal (R' ^ 3) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [Measure.addHaar_ball_of_pos volume 0 hR', fin]
  have subset : (⋃ c ∈ F, ball c s) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) R' :=
    iUnion₂_subset inside
  have le := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) subset
  rw [unionMeasure, big] at le
  simp_rw [each] at le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at le
  have pos : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) one_pos).ne'
  have top : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have le' := (ENNReal.mul_le_mul_iff_left pos top).mp le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at le'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp le'

/-- **A maximal separated family.** If every finite subset of `S` whose points are pairwise
not `close` has at most `K` points, then there is such a subset `F` such that every point of
`S` lies in `F` or is `close` to a point of `F` (in either order). -/
theorem exists_maximal_separated_finset {X : Type*} (S : Set X) (close : X → X → Prop)
    {K : ℕ}
    (bound : ∀ F : Finset X, (F : Set X) ⊆ S →
      (F : Set X).Pairwise (fun x y => ¬ close x y) → F.card ≤ K) :
    ∃ F : Finset X, (F : Set X) ⊆ S ∧ (F : Set X).Pairwise (fun x y => ¬ close x y) ∧
      ∀ x ∈ S, x ∈ F ∨ ∃ y ∈ F, close x y ∨ close y x := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset X, (F : Set X) ⊆ S ∧
    (F : Set X).Pairwise (fun x y => ¬ close x y) ∧ F.card = n
  have P0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨F, hFS, hFsep, hFcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le K) P0
  refine ⟨F, hFS, hFsep, ?_⟩
  intro x hx
  by_contra hnot
  have hxF : x ∉ F := fun h => hnot (Or.inl h)
  have hfar : ∀ y ∈ F, ¬ close x y ∧ ¬ close y x := by
    intro y hy
    refine ⟨fun h => hnot (Or.inr ⟨y, hy, Or.inl h⟩), fun h => hnot (Or.inr ⟨y, hy, Or.inr h⟩)⟩
  have sep : ((insert x F : Finset X) : Set X).Pairwise (fun x y => ¬ close x y) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hFsep, fun y hy _ => ⟨(hfar y hy).1, (hfar y hy).2⟩⟩
  have sub : ((insert x F : Finset X) : Set X) ⊆ S := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hx hFS
  have card : (insert x F).card = Nat.findGreatest P K + 1 := by
    rw [Finset.card_insert_of_notMem hxF, hFcard]
  have le : Nat.findGreatest P K + 1 ≤ K := card ▸ bound _ sub sep
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) le ⟨insert x F, sub, sep, card⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disjoint_balls_card_le
#print axioms TwoAxisHelicoid.exists_maximal_separated_finset
