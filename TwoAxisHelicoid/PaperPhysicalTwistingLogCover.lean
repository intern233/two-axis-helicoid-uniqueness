import TwoAxisHelicoid.PaperPhysicalSlabRadius
import TwoAxisHelicoid.LogarithmicGraphRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function
open scoped Topology ContDiff

/-- Two actual exterior logarithmic graphs on the surface. Their common
coverage is required only on bounded physical height slabs near infinity. -/
def HasPhysicalTwistingGraphPair (M : Set E3) : Prop :=
  ∃ (A : ℝ) (j : Bool → ℂ → M) (u : Bool → ℂ → ℝ),
    (∀ i z, A < z.re → ContDiffAt ℝ ∞ (u i) z) ∧
    (∀ i z, A < z.re → WithLp.ofLp (j i z:E3) = logarithmicGraph (u i) z) ∧
    (∀ i z, A < z.re → ‖fderiv ℝ (u i) z‖ ≤ ‖exp z‖) ∧
    (∀ i, (∀ x : ℝ, A < x → StrictMono (fun t : ℝ => u i ⟨x,t⟩)) ∨
      (∀ x : ℝ, A < x → StrictAnti (fun t : ℝ => u i ⟨x,t⟩))) ∧
    ∀ B : ℝ, ∀ᶠ x : M in cocompact M, |(x:E3) 2| ≤ B →
      ∃ i z, A < z.re ∧ j i z = x

theorem translated_log_graph_coverage {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {A : ℝ} {j : Bool → ℂ → M} {u : Bool → ℂ → ℝ}
    (graph : ∀ i z, A < z.re → WithLp.ofLp (j i z:E3) = logarithmicGraph (u i) z)
    (cover : ∀ B : ℝ, ∀ᶠ x : M in cocompact M, |(x:E3) 2| ≤ B → ∃ i z, A < z.re ∧ j i z = x)
    (a B : ℝ) :
    ∀ᶠ x : M in cocompact M, |(x:E3) 2| ≤ B →
      ∃ i z, 0 ≤ z.re ∧ j i (z+((a+1:ℝ):ℂ)) = x := by
  filter_upwards [cover B,raw_slab_escapes_horizontal_radius hM B (Real.exp (a+1))] with x hx hr
  intro bound
  obtain ⟨i,w,aw,jw⟩ := hx bound
  have rad := hr bound
  rw [←jw,log_graph_physical_radius (graph i w aw)] at rad
  have large := Real.exp_lt_exp.mp rad
  refine ⟨i,w-((a+1:ℝ):ℂ),?_,?_⟩
  · change 0 ≤ w.re-(a+1)
    linarith
  · simpa using jw

theorem log_graph_param_continuousAt {M : Set E3} {A : ℝ} {j : ℂ → M} {u : ℂ → ℝ}
    (smooth : ∀ z : ℂ, A < z.re → ContDiffAt ℝ ∞ u z)
    (graph : ∀ z : ℂ, A < z.re → WithLp.ofLp (j z:E3) = logarithmicGraph u z)
    (z : ℂ) (hz : A < z.re) : ContinuousAt j z := by
  let X := fun p : M => WithLp.ofLp (p:E3)
  have emb : IsEmbedding X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have germ : (X ∘ j) =ᶠ[𝓝 z] logarithmicGraph u := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact graph w hw
  exact emb.isInducing.continuousAt_iff.mpr
    ((logarithmicGraph_contDiffAt (smooth z hz)).continuousAt.congr_of_eventuallyEq germ)

end TwoAxisHelicoid.Paper
