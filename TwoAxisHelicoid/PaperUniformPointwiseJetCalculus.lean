import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff

variable {ι D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- All derivatives (including order zero) at a family of possibly different
centers have bounds independent of the index, separately at each order. -/
structure UniformSmoothJetsAt (f : ι → D → E) (x : ι → D) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (x i)
  bounded : ∀ n : ℕ, ∃ B : ℝ, ∀ i, ‖iteratedFDeriv ℝ n (f i) (x i)‖ ≤ B

theorem UniformSmoothJetsAt.reindex {f : ι → D → E} {x : ι → D} (h : UniformSmoothJetsAt f x)
    {α : Type*} (g : α → ι) : UniformSmoothJetsAt (f ∘ g) (x ∘ g) :=
  ⟨fun j => h.smooth (g j),fun n => (h.bounded n).imp fun _ H j => H (g j)⟩

theorem UniformSmoothJetsAt.fderiv {f : ι → D → E} {x : ι → D} (h : UniformSmoothJetsAt f x) :
    UniformSmoothJetsAt (fun i => _root_.fderiv ℝ (f i)) x := by
  refine ⟨fun i => (h.smooth i).fderiv_right (m := ∞) (by simp), fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using h.bounded (n+1)

theorem UniformSmoothJetsAt.prodMk {f : ι → D → E} {g : ι → D → F} {x : ι → D}
    (hf : UniformSmoothJetsAt f x) (hg : UniformSmoothJetsAt g x) :
    UniformSmoothJetsAt (fun i y => (f i y,g i y)) x := by
  refine ⟨fun i => (hf.smooth i).prodMk (hg.smooth i), fun n => ?_⟩
  obtain ⟨a,ha⟩ := hf.bounded n
  obtain ⟨b,hb⟩ := hg.bounded n
  refine ⟨max a b,fun i => ?_⟩
  rw [iteratedFDeriv_prodMk (hf.smooth i) (hg.smooth i) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (ha i) (hb i)

theorem UniformSmoothJetsAt.fixed [ProperSpace D] {x : ι → D} (g : D → E) (hg : ContDiff ℝ ∞ g)
    {A : ℝ} (bound : ∀ i, ‖x i‖ ≤ A) : UniformSmoothJetsAt (fun _ => g) x := by
  refine ⟨fun _ => hg.contDiffAt, fun n => ?_⟩
  rcases isEmpty_or_nonempty ι with hempty | ⟨i⟩
  · exact ⟨0,fun j => isEmptyElim j⟩
  have hx (j : ι) : x j∈closedBall (0:D) A := by simpa using bound j
  have cont := (hg.continuous_iteratedFDeriv (m := n) (by simp)).norm.continuousOn (s := closedBall (0:D) A)
  obtain ⟨w,_,hm⟩ := (isCompact_closedBall (0:D) A).exists_isMaxOn ⟨_,hx (Classical.choice i)⟩ cont
  exact ⟨_,fun j => hm (hx j)⟩

private theorem neighborhood_finite_smooth {g : D → E} {x : D} (s : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ U : Set D, IsOpen U ∧ x∈U ∧ ContDiffOn ℝ n g U := by
  have he := (s.of_le (show (n:ℕ∞ω)≤∞ by simp)).eventually (by simp)
  obtain ⟨U,sub,op,hx⟩ := _root_.mem_nhds_iff.mp he
  exact ⟨U,op,hx,fun z hz => (show ContDiffAt ℝ n g z from sub hz).contDiffWithinAt⟩

private theorem finite_bounds {f : ι → D → E} {x : ι → D} (hf : UniformSmoothJetsAt f x)
    (n : ℕ) : ∃ B : ℝ, 1≤B ∧ ∀ k≤n, ∀ i, ‖iteratedFDeriv ℝ k (f i) (x i)‖≤B := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := hf.bounded 0
    exact ⟨max 1 b,le_max_left _ _,fun k hk i => Nat.eq_zero_of_le_zero hk ▸ (hb i).trans (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb⟩ := hf.bounded (n+1)
    refine ⟨max a b,ha.trans (le_max_left _ _),fun k hk i => ?_⟩
    rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hs
    · exact (hb i).trans (le_max_right _ _)
    · exact (h _ hs i).trans (le_max_left _ _)

/-- A finite number of uniform jet bounds, suitable for an induction on
the derivatives of a local inverse. -/
structure UniformJetsThrough (n : ℕ) (f : ι → D → E) (x : ι → D) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (x i)
  bounds : ∃ B : ℝ, 1≤B ∧ ∀ k≤n, ∀ i, ‖iteratedFDeriv ℝ k (f i) (x i)‖≤B

theorem UniformSmoothJetsAt.through {f : ι → D → E} {x : ι → D} (hf : UniformSmoothJetsAt f x)
    (n : ℕ) : UniformJetsThrough n f x := ⟨hf.smooth, finite_bounds hf n⟩

theorem UniformJetsThrough.comp {n : ℕ} {f : ι → D → E} {g : ι → E → F} {x : ι → D}
    (hg : UniformJetsThrough n g (fun i => f i (x i))) (hf : UniformJetsThrough n f x) :
    UniformJetsThrough n (fun i => g i ∘ f i) x := by
  refine ⟨fun i => (hg.smooth i).comp _ (hf.smooth i), ?_⟩
  obtain ⟨a,hpa,ha⟩ := hg.bounds
  obtain ⟨b,hb,hB⟩ := hf.bounds
  have non : 0≤a := by linarith
  refine ⟨max 1 ((n.factorial:ℝ)*a*b^n), le_max_left _ _,fun k hkn i => ?_⟩
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (show (k.factorial:ℝ)*a*b^k ≤ (n.factorial:ℝ)*a*b^n from
    mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hkn) non)
      (pow_le_pow_right₀ hb hkn) (by positivity) (by positivity))
  obtain ⟨U,uo,hU,sU⟩ := neighborhood_finite_smooth (hf.smooth i) k
  obtain ⟨V,vo,hV,sV⟩ := neighborhood_finite_smooth (hg.smooth i) k
  have near := inter_mem ((hf.smooth i).continuousAt.preimage_mem_nhds (vo.mem_nhds hV)) (uo.mem_nhds hU)
  obtain ⟨W,sub,wo,hW⟩ := _root_.mem_nhds_iff.mp near
  have incl : W⊆U := fun _ hz => (sub hz).2
  have into : MapsTo (f i) W V := fun _ hz => (sub hz).1
  have hs := norm_iteratedFDerivWithin_comp_le (n := k) sV (sU.mono incl) le_rfl
    vo.uniqueDiffOn wo.uniqueDiffOn into hW (C := a) (D := b)
  rw [iteratedFDerivWithin_of_isOpen k wo hW] at hs
  apply hs
  · intro m hm
    rw [iteratedFDerivWithin_of_isOpen m vo hV]
    exact ha _ (hm.trans hkn) _
  · intro m hm hs
    rw [iteratedFDerivWithin_of_isOpen m wo hW]
    exact (hB m (hs.trans hkn) i).trans (by simpa using pow_le_pow_right₀ hb hm)

theorem UniformSmoothJetsAt.comp {f : ι → D → E} {g : ι → E → F} {x : ι → D}
    (hg : UniformSmoothJetsAt g (fun i => f i (x i))) (hf : UniformSmoothJetsAt f x) :
    UniformSmoothJetsAt (fun i => g i ∘ f i) x := by
  refine ⟨fun i => (hg.smooth i).comp _ (hf.smooth i),fun n => ?_⟩
  obtain ⟨B,_,hB⟩ := ((hg.through n).comp (hf.through n)).bounds
  exact ⟨B,hB n le_rfl⟩

#print axioms UniformJetsThrough.comp
#print axioms UniformSmoothJetsAt.comp
end TwoAxisHelicoid.Paper
