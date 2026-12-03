import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

/-- A closed band of normals on a compact physical cylinder has only finitely
many points over one horizontal position if horizontal projection is locally
one-to-one on that band. It suffices to test the true projection at the
possible accumulation points. -/
theorem finite_fiber_of_local_projection {M Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y] [T1Space Y] {K A : Set M} (ck : IsCompact K) (ca : IsClosed A)
    (P : M → Y) (cp : Continuous P)
    (loc : ∀ x ∈ K ∩ A, ∃ V ∈ 𝓝 x, InjOn P V) (a : Y) :
    (K ∩ A ∩ P ⁻¹' {a}).Finite := by
  apply ((ck.inter_right ca).inter_right (isClosed_singleton.preimage cp)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨V,vn,one⟩ := loc x hx.1
  obtain ⟨U,uv,uo,xu⟩ := mem_nhds_iff.mp vn
  refine ⟨U,uo,?_⟩
  ext y
  constructor
  · intro hy
    exact one (uv hy.1) (uv xu) (hy.2.2.trans hx.2.symm)
  · intro eq
    rcases eq with rfl
    exact ⟨xu,hx⟩

/-- A strictly turning physical seam whose bounded-height integer-turn samples
are finite escapes in both angular directions. -/
theorem proper_height_of_finite_turn_samples {u : ℝ → ℝ} (hu : StrictMono u)
    {p : ℝ} (pp : 0 < p) (finite : ∀ B : ℝ, {n : ℤ | |u (p*(n:ℝ))| ≤ B}.Finite) :
    (∀ L : ℝ, ∃ T : ℝ, ∀ t : ℝ, T < |t| → L ≤ |u t|) ∧
    (∀ L : ℝ, ∃ a b : ℝ, u a < L ∧ L < u b) := by
  have both (B : ℝ) : ∃ t : ℝ, 0 < t ∧ u (-t) < -|B| ∧ |B| < u t := by
    let D := max (|u 0| + 1) (|B| + 1)
    let S := {n : ℤ | |u (p*(n:ℝ))| ≤ D}
    obtain ⟨c,hc⟩ := ((finite D).image (fun n : ℤ => |(n:ℝ)|)).bddAbove
    obtain ⟨m,hm⟩ := exists_nat_gt (max c 0)
    have mp : 0 < (m:ℝ) := (le_max_right c 0).trans_lt hm
    have mc : c < (m:ℝ) := (le_max_left c 0).trans_lt hm
    have out (n : ℤ) (large : c < |(n:ℝ)|) : D < |u (p*(n:ℝ))| := by
      by_contra! bad
      exact large.not_ge (hc (mem_image_of_mem _ bad))
    have pos := out (m:ℤ) (by simpa [abs_of_pos mp] using mc)
    have neg := out (-(m:ℤ)) (by simpa [abs_of_pos mp] using mc)
    let t := p*(m:ℝ)
    have tp : 0 < t := mul_pos pp mp
    have ep : D < |u t| := by simpa [t] using pos
    have en : D < |u (-t)| := by simpa [t] using neg
    have left := hu (show -t < 0 by linarith)
    have right := hu (show 0 < t from tp)
    have d0 := le_max_left (|u 0|+1) (|B|+1)
    have dB := le_max_right (|u 0|+1) (|B|+1)
    change |u 0| + 1 ≤ D at d0
    change |B| + 1 ≤ D at dB
    refine ⟨t,tp,?_,?_⟩
    · rcases (lt_abs.mp en) with hn|hn
      · linarith [le_abs_self (u 0)]
      · linarith
    · rcases (lt_abs.mp ep) with hn|hn
      · linarith
      · linarith [neg_le_abs (u 0)]
  constructor
  · intro L
    obtain ⟨T,tp,down,up⟩ := both L
    refine ⟨T,?_⟩
    intro t ht
    rcases lt_abs.mp ht with h|h
    · exact (le_abs_self L).trans ((up.trans (hu h)).le.trans (le_abs_self _))
    · have lt : t < -T := by linarith
      linarith [hu lt,neg_le_abs (u t),le_abs_self L]
  · intro L
    obtain ⟨t,_,d,h⟩ := both L
    exact ⟨-t,t,by linarith [neg_le_abs L],by linarith [le_abs_self L]⟩

end TwoAxisHelicoid.Paper
