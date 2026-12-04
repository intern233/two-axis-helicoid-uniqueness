import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric TopologicalSpace Topology
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem approximate_secant_projection {f g : E →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C)
    (near : ‖f-g‖ < 1/(2*C)) {v : E} (bound : ‖v‖ ≤ C*|f v|) :
    ‖v‖ ≤ 2*C*|g v| := by
  have coef : C*‖f-g‖ ≤ 1/2 := by
    have cap := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp near
    linarith
  have op := (f-g).le_opNorm v
  have split : |f v| ≤ ‖f-g‖*‖v‖+|g v| := by
    calc
      |f v| = ‖(f-g) v + g v‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(f-g) v‖ + ‖g v‖ := norm_add_le _ _
      _ ≤ ‖f-g‖*‖v‖+|g v| := add_le_add op le_rfl
  nlinarith [mul_le_mul_of_nonneg_left split hC.le,
    mul_le_mul_of_nonneg_right coef (norm_nonneg v)]

variable [FiniteDimensional ℝ E]

/-- Local separation of secants by a real functional, allowed to depend
on the base point, yields a countable cover. On each piece one fixed
functional has a Lipschitz inverse on its image. -/
theorem countable_secant_projection_cover (S : Set E)
    (localProjection : ∀ x ∈ S, ∃ (f : E →L[ℝ] ℝ) (C : ℝ), 0 < C ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → ‖y-x‖ ≤ C*|f (y-x)|) :
    ∃ (U : (ℕ × ℕ × ℕ × ℕ) → Set E) (F : (ℕ × ℕ × ℕ × ℕ) → E →L[ℝ] ℝ)
        (K : (ℕ × ℕ × ℕ × ℕ) → ℝ≥0),
      S = ⋃ i, U i ∧ ∀ i, AntilipschitzWith (K i) (fun p : U i => F i p.val) := by
  classical
  let g := denseSeq (E →L[ℝ] ℝ)
  let center := denseSeq E
  let r (n : ℕ) := 1/((n:ℝ)+1)
  let U (i : ℕ × ℕ × ℕ × ℕ) := {x : E | x ∈ S ∧ dist x (center i.2.2.2) < r i.2.2.1 ∧
    ∀ y ∈ S, dist y (center i.2.2.2) < r i.2.2.1 →
      ‖y-x‖ ≤ (i.2.1:ℝ)*|(g i.1) (y-x)|}
  refine ⟨U,fun i => g i.1,fun i => (i.2.1 : ℝ≥0),?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨f,C,hC,localControl⟩ := localProjection x hx
      obtain ⟨R,hR,near⟩ := Metric.mem_nhds_iff.mp localControl
      obtain ⟨j,hj⟩ := (denseRange_denseSeq (E →L[ℝ] ℝ)).exists_dist_lt f
        (show 0 < 1/(2*C) by positivity)
      obtain ⟨m,hm⟩ := exists_nat_gt (2*C)
      have tend : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n,hn⟩ := (tend.eventually_lt_const (half_pos hR)).exists
      have rp : 0 < r n := by dsimp [r]; positivity
      obtain ⟨k,hk⟩ := (denseRange_denseSeq E).exists_dist_lt x rp
      apply mem_iUnion.mpr
      refine ⟨(j,m,n,k),hx,hk,?_⟩
      intro y hy small
      have close : y ∈ ball x R := by
        rw [mem_ball]
        change dist y (center k) < r n at small
        have triangle := dist_triangle y (center k) x
        rw [dist_comm (center k) x] at triangle
        change dist x (center k) < r n at hk
        linarith
      have bound := approximate_secant_projection (g := g j) hC (by
        simpa only [dist_eq_norm] using hj) (near close hy)
      exact bound.trans (mul_le_mul_of_nonneg_right hm.le (abs_nonneg _))
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1
  · intro i
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have bound := y.property.2.2 x.val x.property.1 x.property.2.1
    simpa only [Subtype.dist_eq,dist_eq_norm,Real.norm_eq_abs,map_sub,NNReal.coe_natCast] using bound

/-- The Hausdorff dimension bound uses the original metric on the set;
no measurability of the point-dependent choices is needed. -/
theorem hausdorff_dimension_le_one_of_secant_projections (S : Set E)
    (localProjection : ∀ x ∈ S, ∃ (f : E →L[ℝ] ℝ) (C : ℝ), 0 < C ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → ‖y-x‖ ≤ C*|f (y-x)|) : dimH S ≤ 1 := by
  obtain ⟨U,F,K,cover,anti⟩ := countable_secant_projection_cover S localProjection
  rw [cover,dimH_iUnion]
  apply iSup_le
  intro i
  have eq : (Subtype.val : U i → E) '' univ = U i := by simp
  calc
    dimH (U i) = dimH (univ : Set (U i)) := by
      conv_lhs => rw [←eq, isometry_subtype_coe.dimH_image]
    _ ≤ dimH ((fun p : U i => F i p.val) '' univ) := (anti i).le_dimH_image _
    _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
    _ = 1 := Real.dimH_univ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.countable_secant_projection_cover
#print axioms TwoAxisHelicoid.Paper.hausdorff_dimension_le_one_of_secant_projections
