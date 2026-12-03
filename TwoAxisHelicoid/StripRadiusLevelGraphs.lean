module

public import TwoAxisHelicoid.CompactParameterLevelGraph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

public section

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped RealInnerProductSpace Topology

/-- A common spatial cylinder for the two ends of each horizontal
section. The end parameters form continuous functions of height.
Both complete end caps up to the crossing lie in the closed cylinder. -/
structure StripRadiusLevelGraphs (W : Bool → ℝ → ℝ → ℂ) (u v lower : ℝ) where
  radius : ℝ
  radius_pos : 0<radius
  large : lower<radius
  crossing : Bool → ℝ → ℝ
  continuous : ∀ i, ContinuousOn (crossing i) (Icc u v)
  outer : ∀ i x, x∈Icc u v → lower<crossing i x ∧ 0<crossing i x
  wall : ∀ i x, x∈Icc u v → ‖W i x (crossing i x)‖=radius
  outward : ∀ i x, x∈Icc u v → 0 < inner ℝ (W i x (crossing i x)) (deriv (W i x) (crossing i x))
  caps : ∀ i x, x=u ∨ x=v → ∀ t∈Icc 0 (crossing i x), ‖W i x t‖≤radius

/-- Uniform escape and strict radial velocity on a compact height
interval give a common radius and transverse side curves. Continuity
of the inverse radius at both height endpoints uses the closed rectangle. -/
theorem strip_radius_level_graphs {W : Bool → ℝ → ℝ → ℂ} {u v : ℝ} (uv : u≤v)
    (joint : ∀ᶠ a : ℝ in atTop, ∀ i, ContinuousOn (Function.uncurry (W i)) (Icc u v ×ˢ Ici a))
    (caps : ∀ i x, x=u ∨ x=v → Continuous (W i x))
    (velocity : ∀ᶠ t : ℝ in atTop, ∀ i x, x∈Icc u v →
      DifferentiableAt ℝ (W i x) t ∧ 0 < inner ℝ (W i x t) (deriv (W i x) t))
    (escape : ∀ L : ℝ, ∀ᶠ t : ℝ in atTop, ∀ i x, x∈Icc u v → L<‖W i x t‖)
    (lower : ℝ) : Nonempty (StripRadiusLevelGraphs W u v lower) := by
  let K := Icc u v
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((joint.and velocity).and (eventually_gt_atTop (max lower 0)))
  have ja := (ha a le_rfl).1.1
  have al := (le_max_left lower 0).trans_lt (ha a le_rfl).2
  have ap := (le_max_right lower 0).trans_lt (ha a le_rfl).2
  have row (i : Bool) (x : ℝ) (hx : x∈K) : StrictMonoOn (fun t => ‖W i x t‖) (Ici a) := by
    have sq : StrictMonoOn (fun t => ‖W i x t‖^2) (Ici a) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · intro t ht
        exact (((ha t ht).1.2 i x hx).1.continuousAt.norm.pow 2).continuousWithinAt
      · intro t ht
        have d := (ha t (interior_subset ht)).1.2 i x hx
        rw [d.1.hasDerivAt.norm_sq.deriv]
        exact mul_pos (by norm_num) d.2
    exact fun t ht s hs ts => (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sq ht hs ts)
  have one (i : Bool) : ∃ b : ℝ, (∀ x∈K, ‖W i x a‖≤b) ∧
      ∀ x, x=u ∨ x=v → ∀ t∈Icc (0:ℝ) a, ‖W i x t‖≤b := by
    have atBase : ContinuousOn (fun x => W i x a) K := (ja i).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,le_rfl⟩)
    obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn atBase
    obtain ⟨p,hp⟩ := (show IsCompact (Icc (0:ℝ) a) from isCompact_Icc).exists_bound_of_continuousOn (caps i u (Or.inl rfl)).continuousOn
    obtain ⟨q,hq⟩ := (show IsCompact (Icc (0:ℝ) a) from isCompact_Icc).exists_bound_of_continuousOn (caps i v (Or.inr rfl)).continuousOn
    refine ⟨max b (max p q),fun x hx => (hb x hx).trans (le_max_left _ _),?_⟩
    intro x side t ht
    rcases side with rfl|rfl
    · exact (hp t ht).trans ((le_max_left p q).trans (le_max_right _ _))
    · exact (hq t ht).trans ((le_max_right p q).trans (le_max_right _ _))
  choose b hb using one
  let R := max (max (b false) (b true)) (max lower 0)+1
  have allb (i : Bool) : b i≤R := by
    have h : b i≤max (b false) (b true) := by cases i <;> apply_rules [le_max_left,le_max_right]
    exact h.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have R0 : 0<R := by
    dsimp only [R]
    linarith only [le_max_right lower 0,le_max_right (max (b false) (b true)) (max lower 0)]
  have RL : lower<R := by
    dsimp only [R]
    linarith only [le_max_left lower 0,le_max_right (max (b false) (b true)) (max lower 0)]
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((escape R).and (eventually_ge_atTop a))
  have aT := (hT T le_rfl).2
  have level (i : Bool) : ∃ f : ℝ → ℝ, ContinuousOn f K ∧
      ∀ x∈K, f x∈Icc a T ∧ ‖W i x (f x)‖=R := by
    apply compact_parameter_level_graph (K:=K) isCompact_Icc aT (f:=fun p => ‖W i p.2 p.1‖) (s:=fun _ => R)
    · exact (ja i).norm.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2,hp.1.1⟩)
    · intro x hx
      exact (row i x hx).mono fun _ ht => ht.1
    · exact continuous_const.continuousOn
    · intro x hx
      exact ⟨((hb i).1 x hx).trans (allb i),((hT T le_rfl).1 i x hx).le⟩
  choose f hc hf using level
  refine ⟨⟨R,R0,RL,f,hc,fun i x hx => ⟨al.trans_le (hf i x hx).1.1,ap.trans_le (hf i x hx).1.1⟩,
    fun i x hx => (hf i x hx).2,fun i x hx => ((ha _ (hf i x hx).1.1).1.2 i x hx).2,?_⟩⟩
  intro i x hcap t ht
  have hx : x∈K := hcap.elim (fun h => h ▸ left_mem_Icc.mpr uv) (fun h => h ▸ right_mem_Icc.mpr uv)
  by_cases small : t≤a
  · exact ((hb i).2 x hcap t ⟨ht.1,small⟩).trans (allb i)
  · rw [←(hf i x hx).2]
    exact (row i x hx).monotoneOn (le_of_not_ge small) (hf i x hx).1.1 ht.2

end TwoAxisHelicoid
