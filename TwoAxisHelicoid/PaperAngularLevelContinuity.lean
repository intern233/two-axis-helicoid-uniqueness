import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- In a family of strictly monotone onto height profiles, the unique
angle at a given height varies continuously with the radial parameter.
Pointwise continuity in that parameter is enough. -/
theorem continuous_unique_angle_of_monotone_profiles {X : Type*} [TopologicalSpace X]
    (u : X → ℝ → ℝ) (cont : ∀ t, Continuous (fun x => u x t))
    (mono : ∀ x, StrictMono (u x)) (onto : ∀ x, Surjective (u x)) (c : ℝ) :
    ∃ θ : X → ℝ, Continuous θ ∧ (∀ x, u x (θ x)=c) ∧ ∀ x t,u x t=c → t=θ x := by
  choose θ hθ using fun x => onto x c
  refine ⟨θ,continuous_iff_continuousAt.mpr (fun x => ?_),hθ,fun x t ht => (mono x).injective (ht.trans (hθ x).symm)⟩
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have near : ∀ᶠ y in 𝓝 x, u y l<c :=
      ((isOpen_Iio.preimage (cont l)).mem_nhds ((mono x hl).trans_eq (hθ x)))
    filter_upwards [near] with y hy
    exact (mono y).lt_iff_lt.mp (hy.trans_eq (hθ y).symm)
  · intro r hr
    have near : ∀ᶠ y in 𝓝 x, c<u y r :=
      ((isOpen_Ioi.preimage (cont r)).mem_nhds ((hθ x).symm.trans_lt (mono x hr)))
    filter_upwards [near] with y hy
    exact (mono y).lt_iff_lt.mp ((hθ y).trans_lt hy)

/-- If every interior point can be exceeded while staying in the
interval, its maximum is at the two equal endpoint values. -/
private theorem no_interior_max_on_real_interval {a b : ℝ} (ab : a<b) {f : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (eq : f a=f b)
    (up : ∀ t∈Ioo a b, ∃ x∈Ioo a b, f t<f x) :
    ∀ x∈Icc a b, f x≤f a := by
  obtain ⟨k,km,largest⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr ab.le⟩ cf
  have ek : f k=f a := by
    rcases km.1.eq_or_lt with e|lo
    · exact congrArg f e.symm
    rcases km.2.eq_or_lt with e|hi
    · exact (congrArg f e).trans eq.symm
    obtain ⟨x,hx,more⟩ := up k ⟨lo,hi⟩
    exact (more.not_ge (largest (Ioo_subset_Icc_self hx))).elim
  exact fun x hx => (largest hx).trans_eq ek

/-- A continuous real coordinate which takes both larger and smaller
values in each open subinterval cannot identify the two endpoints. -/
theorem real_interval_coordinate_separates_ends {a b : ℝ} (ab : a<b) {f : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b))
    (osc : ∀ t∈Ioo a b, (∃ x∈Ioo a b, f t<f x) ∧ (∃ x∈Ioo a b, f x<f t)) :
    f a≠f b := by
  intro eq
  have hi := no_interior_max_on_real_interval ab cf eq (fun t ht => (osc t ht).1)
  have lo := no_interior_max_on_real_interval (f:=fun t => -f t) ab cf.neg (congrArg Neg.neg eq)
    (fun t ht => by
      obtain ⟨x,hx,lt⟩ := (osc t ht).2
      exact ⟨x,hx,neg_lt_neg lt⟩)
  obtain ⟨m,am,mb⟩ := exists_between ab
  obtain ⟨x,hx,more⟩ := (osc m ⟨am,mb⟩).1
  have a1 := hi x (Ioo_subset_Icc_self hx)
  have a2 := lo m ⟨am.le,mb.le⟩
  linarith

end TwoAxisHelicoid.Paper
