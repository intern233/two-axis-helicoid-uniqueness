import TwoAxisHelicoid.SectorHarnackChain
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology

/-- Extend control of a positive separation beyond the last centrally controlled angle by integrating its genuine logarithmic derivative. -/
theorem angular_separation_beyond_a_controlled_subarc {w : ℝ → ℝ} {b K W δ : ℝ}
    (K0 : 0 ≤ K) (W0 : 0 ≤ W) (δ0 : 0 ≤ δ)
    (positive : ∀ θ ∈ Icc 0 b, 0 < w θ)
    (diff : ∀ θ ∈ Icc 0 b, DifferentiableAt ℝ w θ)
    (rate : ∀ θ ∈ Icc 0 b, deriv w θ ≤ δ * w θ)
    (central : ∀ θ ∈ Icc 0 b, θ ≤ K → w θ ≤ W) :
    ∀ θ ∈ Icc 0 b, w θ ≤ W * Real.exp (δ * max (b-K) 0) := by
  intro y hy
  have e1 : 1 ≤ Real.exp (δ * max (b-K) 0) := Real.one_le_exp (mul_nonneg δ0 (le_max_right _ _))
  by_cases h : y ≤ K
  · exact (central y hy h).trans (le_mul_of_one_le_right W0 e1)
  have ky := le_of_not_ge h
  have hK : K ∈ Icc 0 b := ⟨K0,ky.trans hy.2⟩
  let f := fun x => Real.log (w x)
  have df : ∀ x ∈ Icc 0 b, HasDerivAt f (deriv w x / w x) x := fun x hx => (diff x hx).hasDerivAt.log (positive x hx).ne'
  have incl : interior (Icc (0:ℝ) b) ⊆ Icc 0 b := interior_subset
  have ht := (convex_Icc (0:ℝ) b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => (df x (incl hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(df x (incl hx)).deriv]; exact (div_le_iff₀ (positive x (incl hx))).mpr (rate x (incl hx))) K hK y hy ky
  have cmp : f y ≤ f K + δ * max (b-K) 0 := by
    have yl : y-K ≤ max (b-K) 0 := (sub_le_sub_right hy.2 _).trans (le_max_left _ _)
    linarith only [ht,mul_le_mul_of_nonneg_left yl δ0]
  have := Real.exp_le_exp.mpr cmp
  dsimp only [f] at this
  rw [Real.exp_add,Real.exp_log (positive y hy),Real.exp_log (positive K hK)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (central K hK le_rfl) (Real.exp_pos _).le)

/-- The endpoint height of a true one-variable multigraph slice is bounded by the central turn height plus the sum of genuinely consecutive sheet differences. The derivative is required only up to the last place where both sheets exist. -/
theorem a_real_angular_slice_of_an_ordered_conical_multigraph_at_its_first_side_contact_obeys_a_total_height_bound_from_central_separation
    {u : ℝ → ℝ} {P b K B W δ : ℝ} (period : 0 < P) (endpos : 0 ≤ b)
    (K0 : 0 ≤ K) (W0 : 0 ≤ W) (δ0 : 0 ≤ δ)
    (center : ∀ θ ∈ Icc 0 P, θ ≤ b → |u θ| ≤ B)
    (positive : ∀ θ ∈ Icc 0 (b-P), 0 < u θ - u (θ+P))
    (diff : ∀ θ ∈ Icc 0 (b-P), DifferentiableAt ℝ (fun t => u t - u (t+P)) θ)
    (rate : ∀ θ ∈ Icc 0 (b-P), deriv (fun t => u t - u (t+P)) θ ≤ δ * (u θ-u (θ+P)))
    (central : ∀ θ ∈ Icc 0 (b-P), θ ≤ K → u θ - u (θ+P) ≤ W) :
    |u b| ≤ B + (b/P) * (W * Real.exp (δ * max (b-P-K) 0)) := by
  let D := W * Real.exp (δ * max (b-P-K) 0)
  have d0 : 0 ≤ D := mul_nonneg W0 (Real.exp_pos _).le
  have sep := angular_separation_beyond_a_controlled_subarc K0 W0 δ0 positive diff rate central
  let n : ℕ := ⌊b/P⌋₊
  have nle : (n:ℝ) ≤ b/P := Nat.floor_le (div_nonneg endpos period.le)
  have lt : b/P < (n:ℝ)+1 := Nat.lt_floor_add_one _
  let r := b-(n:ℝ)*P
  have r0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ period).mp nle)
  have rP : r ≤ P := by have h := (div_lt_iff₀ period).mp lt; dsimp only [r]; linarith
  have rb : r ≤ b := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) period.le)
  have ind : ∀ i : ℕ, i ≤ n → |u (r+(i:ℝ)*P)| ≤ B+(i:ℝ)*D := by
    intro i
    induction i with
    | zero => intro _; simpa using center r ⟨r0,rP⟩ rb
    | succ i ih =>
      intro hi
      have old := ih (Nat.le_of_succ_le hi)
      let y := r+(i:ℝ)*P
      have up : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      push_cast at up
      have ey : y ∈ Icc 0 (b-P) := by
        refine ⟨add_nonneg r0 (mul_nonneg (Nat.cast_nonneg _) period.le),?_⟩
        dsimp only [y,r]
        nlinarith only [mul_le_mul_of_nonneg_right up period.le]
      have lo := positive y ey
      have high : u y-u (y+P) ≤ D := sep y ey
      have mem : |u (y+P)| ≤ |u y|+D := by
        rw [abs_le]
        constructor <;> linarith only [high,lo,neg_abs_le (u y),le_abs_self (u y),d0]
      push_cast
      rw [show r+((i:ℝ)+1)*P=y+P by dsimp only [y];ring]
      change |u y| ≤ _ at old
      linarith only [old,mem]
  have h := ind n le_rfl
  rw [show r+(n:ℝ)*P=b by dsimp only [r];ring] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right nle d0) B)
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.a_real_angular_slice_of_an_ordered_conical_multigraph_at_its_first_side_contact_obeys_a_total_height_bound_from_central_separation
