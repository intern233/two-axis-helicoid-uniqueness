import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.LocallyCompact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric
open scoped Topology

open Classical in
noncomputable def physicalTailZeroExtension {M : Type*} (W F : M → ℂ) (S : Set M) (j : ℂ → M) (w : ℂ) : ℂ :=
  if w ∈ W '' S then F (j w) else 0

/-- A local right inverse on the image of a closed physical tail escapes
every compact set when the measured coordinate approaches a point
outside that image. Compact subpatch images suffice. -/
theorem lifts_escape_outside_closed_tail_image {M : Type*} [TopologicalSpace M]
    {W : M → ℂ} {S : Set M} (cs : IsClosed S) (cw : ContinuousOn W S)
    {j : ℂ → M} (lift : ∀ w ∈ W '' S, j w ∈ S ∧ W (j w)=w)
    {q : ℂ} (outside : q ∉ W '' S) :
    Tendsto j (𝓝[W '' S] q) (cocompact M) := by
  intro V hV
  obtain ⟨K,ck,sub⟩ := mem_cocompact.mp hV
  let A := W '' (K ∩ S)
  have ca : IsCompact A := (ck.inter_right cs).image_of_continuousOn (cw.mono inter_subset_right)
  have qa : q ∈ Aᶜ := fun h => outside (image_mono inter_subset_right h)
  have avoid : Aᶜ ∈ 𝓝[W '' S] q := mem_nhdsWithin_of_mem_nhds (ca.isClosed.isOpen_compl.mem_nhds qa)
  change ∀ᶠ w in 𝓝[W '' S] q, j w∈V
  filter_upwards [avoid,self_mem_nhdsWithin] with w no hw
  apply sub
  intro hk
  exact no ⟨j w,⟨hk,(lift w hw).1⟩,(lift w hw).2⟩

/-- A physical function that decays at infinity within each bounded
real-height window, pulled back by a right inverse on the measured
image, is continuous after extension by zero at every exterior point. -/
theorem physical_zero_extension_continuous_outside {M : Type*} [TopologicalSpace M]
    {W F : M → ℂ} {S : Set M} (cs : IsClosed S) (cw : ContinuousOn W S)
    {j : ℂ → M} (lift : ∀ w ∈ W '' S, j w ∈ S ∧ W (j w)=w)
    (decay : ∀ H ε : ℝ, 0<ε → ∀ᶠ p in cocompact M, |(W p).re| ≤ H → ‖F p‖ < ε)
    {q : ℂ} (outside : q ∉ W '' S) :
    ContinuousAt (physicalTailZeroExtension W F S j) q := by
  classical
  unfold physicalTailZeroExtension
  rw [Metric.continuousAt_iff]
  intro ε ep
  have lifts := lifts_escape_outside_closed_tail_image cs cw lift outside
  have small := lifts.eventually (decay (|q.re|+1) ε ep)
  have strip : ∀ᶠ w : ℂ in 𝓝 q, |w.re| < |q.re|+1 :=
    (show ContinuousAt (fun w : ℂ => |w.re|) q from (continuous_abs.comp continuous_re).continuousAt).tendsto.eventually_lt_const (show (|q.re| : ℝ) < |q.re| + 1 by linarith)
  have both : ∀ᶠ w : ℂ in 𝓝[W '' S] q, ‖F (j w)‖<ε := by
    filter_upwards [small,mem_nhdsWithin_of_mem_nhds strip,self_mem_nhdsWithin] with w h lim hw
    apply h
    rw [(lift w hw).2]
    exact lim.le
  rw [eventually_nhdsWithin_iff] at both
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp both
  refine ⟨δ,dp,fun w hw => ?_⟩
  rw [ite_eq_right outside]
  by_cases h : w ∈ W '' S
  · rw [ite_eq_left h,dist_zero_right]
    exact near hw h
  · simpa only [ite_eq_right h,dist_self] using ep

#print axioms lifts_escape_outside_closed_tail_image
#print axioms physical_zero_extension_continuous_outside
end TwoAxisHelicoid.Paper
