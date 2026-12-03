import TwoAxisHelicoid.PaperActualLogSheetProper
import TwoAxisHelicoid.PaperLogSheetBoundedHeight
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Filter Metric
open scoped Topology ContDiff

/-- The ambient surface is supplied only in the raw form used in the
paper. A separated full log graph given solely by its smooth scalar
height and membership in the surface is automatically physically proper
on a buffered exterior; both angular tails escape in height uniformly
on each bounded radial band. -/
theorem raw_full_log_sheet_escapes_in_height {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) (a : ℝ) {u : ℂ → ℝ}
    (smooth : ∀ z:ℂ,a<z.re → ContDiffAt ℝ ∞ u z)
    (onSurface : ∀ z:ℂ,a<z.re → coordinateToEuclidean (logarithmicGraph u z)∈M)
    (sep : (∀ z:ℂ, a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ, a<z.re → u (z+logarithmicGraphStep)<u z)) :
    IsProperMap (fun q : {z:ℂ // 0≤z.re} => logarithmicGraph u (insideLogHalfPlane a q)) ∧
    ∀ R H : ℝ, ∃ C : ℝ, ∀ q : {z:ℂ // 0≤z.re}, (q:ℂ).re≤R → |u (insideLogHalfPlane a q)|≤H →
      |(q:ℂ).im|≤C := by
  classical
  obtain ⟨s,im⟩ := hM
  have pre (z : ℂ) (h : a<z.re) : ∃ p:s.carrier, s.position p=logarithmicGraph u z := by
    have inside := onSurface z h
    rw [←im] at inside
    obtain ⟨p,hp⟩ := inside
    exact ⟨p,congrArg WithLp.ofLp hp⟩
  obtain ⟨base,_⟩ := pre ((a+1:ℝ):ℂ) (by simpa only [ofReal_re] using lt_add_one a)
  have every : ∀ z:ℂ, ∃ p:s.carrier, a<z.re → s.position p=logarithmicGraph u z := by
    intro z
    by_cases hz : a<z.re
    · obtain ⟨p,eq⟩ := pre z hz
      exact ⟨p,fun _ => eq⟩
    · exact ⟨base,fun e => (hz e).elim⟩
  choose j hj using every
  have reg := smooth_surface_regular_manifold_chart s.smooth s.immersion
  let _ : LocallyPathConnectedSpace s.carrier := ChartedSpace.locallyPathConnectedSpace ℂ s.carrier
  have proper := smooth_separated_log_sheet_is_proper s.closedEmbedding reg a smooth hj sep
  let f := fun q:{z:ℂ // 0≤z.re} => j (insideLogHalfPlane a q)
  have eq : s.position ∘ f=(fun q:{z:ℂ // 0≤z.re} => logarithmicGraph u (insideLogHalfPlane a q)) :=
    funext (fun q => hj _ (insideLogHalfPlane a q).2)
  have raw := eq ▸ s.closedEmbedding.isProperMap.comp proper
  exact ⟨raw,proper_log_sheet_bounded_height_bounds_angle raw⟩

end TwoAxisHelicoid.Paper
