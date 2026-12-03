import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter
open scoped Topology

/-- The genuine complex exponential from an open right half-plane covers
the full exterior of the corresponding centered circle. -/
theorem log_half_plane_covers_exterior (a : ℝ) :
    IsCoveringMap (fun q : {z:ℂ // a<z.re} =>
      (⟨exp (q:ℂ), by simpa only [norm_exp,Real.exp_lt_exp] using q.2⟩ :
        {w:ℂ // Real.exp a < ‖w‖})) := by
  let V := {w:ℂ | Real.exp a < ‖w‖}
  have subset : V⊆{0}ᶜ := by
    intro w hw zero
    have e : w=0 := zero
    have t : Real.exp a < ‖w‖ := hw
    rw [e,norm_zero] at t
    exact (Real.exp_pos a).not_gt t
  have c := (Complex.isCoveringMapOn_exp.mono subset).isCoveringMap_restrictPreimage
  have domain : {z:ℂ | a<z.re}=exp ⁻¹' V := by
    ext z
    simp [V,norm_exp]
  exact c.comp_homeomorph (.setCongr domain)

/-- A closed sheet in an open region gives an ambient closed embedding
when its entire image is already contained in a closed interior region. -/
theorem closed_sheet_inside_closed_region {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {U K : Set X} {j : E → U} (ce : IsClosedEmbedding j)
    (ck : IsClosed K) (inside : K⊆U) (away : ∀ e,(j e:X)∈K) :
    IsClosedEmbedding (fun e => (j e:X)) := by
  refine ⟨IsEmbedding.subtypeVal.comp ce.isEmbedding,?_⟩
  obtain ⟨C,c,eq⟩ := IsInducing.subtypeVal.image_eq_isClosed_inter_range ce.isClosed_range
  have part : Subtype.val '' range j=C∩K := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨v,⟨q,rfl⟩,rfl⟩ := hx
      exact ⟨(eq.subset ⟨j q,⟨q,rfl⟩,rfl⟩).1,away q⟩
    · intro x h
      exact eq.symm.subset ⟨h.1,⟨⟨x,inside h.2⟩,rfl⟩⟩
  change IsClosed (range (Subtype.val ∘ j))
  rw [range_comp,part]
  exact c.inter ck

/-- Translation by a real number embeds the closed right half-plane a
positive distance inside any given open log-radius half-plane. -/
def insideLogHalfPlane (a : ℝ) (q : {z:ℂ // 0≤z.re}) : {z:ℂ // a<z.re} :=
  ⟨(q:ℂ)+((a+1:ℝ):ℂ),by simp only [add_re,ofReal_re]; linarith [q.2]⟩

theorem inside_log_half_plane_closed_embedding (a : ℝ) :
    IsClosedEmbedding (insideLogHalfPlane a) := by
  have closed : IsClosed {z:ℂ | 0≤z.re} := isClosed_le continuous_const continuous_re
  exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    ((Homeomorph.addRight ((a+1:ℝ):ℂ)).isClosedEmbedding.comp closed.isClosedEmbedding_subtypeVal)

end TwoAxisHelicoid.Paper
