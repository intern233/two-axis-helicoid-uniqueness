import TwoAxisHelicoid.NullEuclideanMetric
import TwoAxisHelicoid.RegularGraphCoordinates
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Lengths of curves in the parameter disk (fact T12)

Fact T12 of `audit/independent-annals-20261127/spacer-route-maxprinciple.md` §2, the length
bookkeeping of Props 5.2 (II.3.3), 5.4 (the corrected (II.3.6)) and 5.5 ((D)).

The length of a piece `u : ℝ → ℂ` of a path on `s ⊆ ℝ` is the Euclidean length of its image,
`eVariationOn (fun t => coordinateToEuclidean (F (u t))) s`.

* `param_disk_cross_coord_sub_le_dist`, `param_disk_cross_radius_sub_le_dist`,
  `param_disk_cross_norm_sub_le_dist`: the coordinates, the horizontal radius
  `‖spatialGraphProjection 0 1 ·‖` and the norm are `1`-Lipschitz for the Euclidean distance.
* `param_disk_cross_ofReal_le_eVariationOn` (T12 (a)): the variation dominates every distance
  between two of its values.
* `param_disk_cross_eVariationOn_split`, `_shift`, `_congr`: additivity, translation invariance
  and congruence on intervals.
* `param_disk_cross_visits` (T12 (b)): a path that visits the sets `S i`, `i ∈ s`, and whose
  pieces between visits of two different sets have variation at least `d`, has
  `card s * d ≤ variation + d`. `param_disk_cross_count_bound` turns this into
  `(M - 1) ρ ≤ length` once `M ≤ card s`.
* `param_disk_cross_path_eVariationOn`: the variation of a `Path` over `unitInterval` equals
  that of its extension over `[0, 1]`.
-/

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology

/-! ### Lipschitz bounds -/

theorem param_disk_cross_projection_sq (v : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  show v 0 * v 0 + v 1 * v 1 = v 0 ^ 2 + v 1 ^ 2
  ring

theorem param_disk_cross_euclid_sq (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Fin.sum_univ_three]

theorem param_disk_cross_projection_le_euclid (v : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 v‖ ≤ ‖coordinateToEuclidean v‖ := by
  have h1 := param_disk_cross_projection_sq v
  have h2 := param_disk_cross_euclid_sq v
  nlinarith [norm_nonneg (spatialGraphProjection 0 1 v), norm_nonneg (coordinateToEuclidean v),
    sq_nonneg (v 2)]

theorem param_disk_cross_coord_sub_le_dist (v w : Fin 3 → ℝ) (i : Fin 3) :
    |v i - w i| ≤ dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (coordinateToEuclidean v - coordinateToEuclidean w) i
  simpa [Real.norm_eq_abs] using h

theorem param_disk_cross_radius_sub_le_dist (v w : Fin 3 → ℝ) :
    |‖spatialGraphProjection 0 1 v‖ - ‖spatialGraphProjection 0 1 w‖| ≤
      dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, dist_eq_norm, ← map_sub]
  exact param_disk_cross_projection_le_euclid (v - w)

theorem param_disk_cross_norm_sub_le_dist (v w : Fin 3 → ℝ) :
    |‖coordinateToEuclidean v‖ - ‖coordinateToEuclidean w‖| ≤
      dist (coordinateToEuclidean v) (coordinateToEuclidean w) := by
  rw [dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

/-! ### Variation on intervals -/

/-- **T12 (a).** The variation on `s` dominates `d` whenever `d` is at most the distance between
two values at points of `s`. -/
theorem param_disk_cross_ofReal_le_eVariationOn {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    {s : Set ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) {d : ℝ} (hd : d ≤ dist (f a) (f b)) :
    ENNReal.ofReal d ≤ eVariationOn f s :=
  calc ENNReal.ofReal d ≤ ENNReal.ofReal (dist (f a) (f b)) := ENNReal.ofReal_le_ofReal hd
    _ = edist (f a) (f b) := (edist_dist _ _).symm
    _ ≤ eVariationOn f s := eVariationOn.edist_le f ha hb

theorem param_disk_cross_eVariationOn_split {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  have h := eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)
  simpa only [univ_inter] using h

theorem param_disk_cross_eVariationOn_shift {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    (h a b : ℝ) :
    eVariationOn (fun t => f (t - h)) (Icc a b) = eVariationOn f (Icc (a - h) (b - h)) := by
  have key := eVariationOn.comp_eq_of_monotoneOn f (t := Icc a b) (fun t => t - h)
    (fun x _ y _ hxy => by linarith)
  rw [image_sub_const_Icc] at key
  exact key

theorem param_disk_cross_eVariationOn_congr {E : Type*} [PseudoMetricSpace E] {f g : ℝ → E}
    {s : Set ℝ} (h : ∀ t ∈ s, f t = g t) : eVariationOn f s = eVariationOn g s :=
  eVariationOn.eq_of_edist_zero_on (fun t ht => by rw [h t ht, edist_self])

/-- The variation of a `Path`, as a function on `unitInterval`, is that of its extension to `ℝ`
on `[0, 1]`. -/
theorem param_disk_cross_path_eVariationOn {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {x y : X} (γ : Path x y) (g : X → E) :
    eVariationOn (fun t => g (γ t)) univ = eVariationOn (fun t => g (γ.extend t)) (Icc 0 1) := by
  have key := eVariationOn.comp_eq_of_monotoneOn (fun t => g (γ.extend t))
    (t := (univ : Set unitInterval)) Subtype.val (fun a _ b _ hab => hab)
  have h1 : ((fun t => g (γ.extend t)) ∘ Subtype.val) = fun t : unitInterval => g (γ t) := by
    funext t
    simp
  rw [h1, image_univ, Subtype.range_coe] at key
  exact key

/-! ### T12 (b): counting visits -/

/-- **T12 (b).** Let `f` visit the set `S i` at time `time i ∈ [T₀, T₁]` for every `i ∈ s`, and let
every piece `[a, b] ⊆ [T₀, T₁]` from a point of `S i` to a point of `S j`, `i ≠ j`, have variation
at least `d`. Then `card s * d ≤ var f [T₀, T₁] + d`. -/
theorem param_disk_cross_visits {E : Type*} [PseudoMetricSpace E] (f : ℝ → E) {ι : Type*}
    [DecidableEq ι] (S : ι → Set E) (time : ι → ℝ) {d : ENNReal} {T₀ T₁ : ℝ} (s : Finset ι)
    (visit : ∀ i ∈ s, time i ∈ Icc T₀ T₁ ∧ f (time i) ∈ S i)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b : ℝ, T₀ ≤ a → a ≤ b → b ≤ T₁ →
      f a ∈ S i → f b ∈ S j → d ≤ eVariationOn f (Icc a b)) :
    (s.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T₁) + d := by
  have key : ∀ s' : Finset ι, s' ⊆ s → ∀ T : ℝ, T ≤ T₁ → (∀ i ∈ s', time i ≤ T) →
      (s'.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T) + d := by
    intro s'
    refine Finset.induction_on_max_value (motive := fun s' : Finset ι => s' ⊆ s → ∀ T : ℝ,
      T ≤ T₁ → (∀ i ∈ s', time i ≤ T) →
        (s'.card : ENNReal) * d ≤ eVariationOn f (Icc T₀ T) + d) time s' ?_ ?_
    · intro _ T _ _
      simp
    · intro a s' notMem maxa ih sub T hT hle
      have aS : a ∈ s := sub (Finset.mem_insert_self a s')
      have sub' : s' ⊆ s := (Finset.subset_insert a s').trans sub
      have aT : time a ≤ T := hle a (Finset.mem_insert_self a s')
      rw [Finset.card_insert_of_notMem notMem]
      rcases s'.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨b, hb, bmax⟩ := s'.exists_max_image time hne
        have bS : b ∈ s := sub' hb
        have ba : time b ≤ time a := maxa b hb
        have ih' := ih sub' (time b) (ba.trans (aT.trans hT)) bmax
        have hab : b ≠ a := fun h => notMem (h ▸ hb)
        have sepba := sep b bS a aS hab (time b) (time a) (visit b bS).1.1 ba (visit a aS).1.2
          (visit b bS).2 (visit a aS).2
        have split := param_disk_cross_eVariationOn_split f (visit b bS).1.1 ba
        have mono := eVariationOn.mono f (Icc_subset_Icc_right aT : Icc T₀ (time a) ⊆ Icc T₀ T)
        calc ((s'.card + 1 : ℕ) : ENNReal) * d = (s'.card : ENNReal) * d + d := by
              push_cast; ring
          _ ≤ (eVariationOn f (Icc T₀ (time b)) + d) + d := by gcongr
          _ ≤ (eVariationOn f (Icc T₀ (time b)) + eVariationOn f (Icc (time b) (time a))) + d := by
              gcongr
          _ = eVariationOn f (Icc T₀ (time a)) + d := by rw [split]
          _ ≤ eVariationOn f (Icc T₀ T) + d := by gcongr
  exact key s subset_rfl T₁ le_rfl (fun i hi => (visit i hi).1.2)

/-- From `n * ρ ≤ L + ρ` and `M ≤ n` to `(M - 1) ρ ≤ L`. -/
theorem param_disk_cross_count_bound {L : ENNReal} {ρ : ℝ} (ρpos : 0 ≤ ρ) {M n : ℕ}
    (hn : M ≤ n) (h : (n : ENNReal) * ENNReal.ofReal ρ ≤ L + ENNReal.ofReal ρ) :
    ENNReal.ofReal (((M:ℝ) - 1) * ρ) ≤ L := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [ENNReal.ofReal_of_nonpos (by simp; linarith)]
    exact zero_le
  · have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h1 : ENNReal.ofReal (((M:ℝ) - 1) * ρ) + ENNReal.ofReal ρ =
        (M : ENNReal) * ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_add (by nlinarith) ρpos,
        show ((M:ℝ) - 1) * ρ + ρ = (M:ℝ) * ρ by ring, ENNReal.ofReal_mul (Nat.cast_nonneg M),
        ENNReal.ofReal_natCast]
    have h2 : (M : ENNReal) * ENNReal.ofReal ρ ≤ (n : ENNReal) * ENNReal.ofReal ρ := by
      gcongr
    have h3 : ENNReal.ofReal (((M:ℝ) - 1) * ρ) + ENNReal.ofReal ρ ≤ L + ENNReal.ofReal ρ :=
      h1 ▸ h2.trans h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3

/-- `ofReal (a - b) ≤ c` from `ofReal a ≤ ofReal b + c` for `b ≥ 0`. -/
theorem param_disk_cross_ofReal_sub_le {a b : ℝ} {c : ENNReal} (hb : 0 ≤ b)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal b + c) : ENNReal.ofReal (a - b) ≤ c := by
  rw [ENNReal.ofReal_sub a hb]
  exact tsub_le_iff_left.mpr h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.param_disk_cross_projection_le_euclid
#print axioms TwoAxisHelicoid.param_disk_cross_coord_sub_le_dist
#print axioms TwoAxisHelicoid.param_disk_cross_radius_sub_le_dist
#print axioms TwoAxisHelicoid.param_disk_cross_norm_sub_le_dist
#print axioms TwoAxisHelicoid.param_disk_cross_ofReal_le_eVariationOn
#print axioms TwoAxisHelicoid.param_disk_cross_eVariationOn_split
#print axioms TwoAxisHelicoid.param_disk_cross_eVariationOn_shift
#print axioms TwoAxisHelicoid.param_disk_cross_eVariationOn_congr
#print axioms TwoAxisHelicoid.param_disk_cross_path_eVariationOn
#print axioms TwoAxisHelicoid.param_disk_cross_visits
#print axioms TwoAxisHelicoid.param_disk_cross_count_bound
#print axioms TwoAxisHelicoid.param_disk_cross_ofReal_sub_le
