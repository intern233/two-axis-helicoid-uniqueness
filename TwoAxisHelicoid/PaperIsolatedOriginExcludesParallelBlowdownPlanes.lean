import TwoAxisHelicoid.PaperRawIsolatedPlaneBlowdownImpossible
import TwoAxisHelicoid.TwoAxisBlowdownThirdAxisMiss
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology
noncomputable section

/-- An isolated-origin blowdown for the given axes must have an actual
spatial limit point off their plane. This concerns a single sequence. -/
theorem raw_isolated_origin_blowdown_has_off_plane_limit (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a:ℕ→ℝ) (positive:∀ n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    (S L:Set E3) (isolated:S⊆{0})
    (regular:∀ x∉S, ∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (outside:∀ y∉L,∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U) :
    ∃ x∈L,x 1≠0 := by
  by_contra! all
  apply raw_blowdown_not_only_axes_plane_off_isolated_origin s horizontal vertical a positive shrinks
    (fun x nonzero => regular x (fun h => nonzero (isolated h)))
  intro y off
  exact outside y fun mem => off (all y mem)

/-- In particular an isolated singularity cannot coexist with a flat
lamination by complete planes parallel to the two given axes: a translated
plane would provide a forbidden transverse regular point on the third axis. -/
theorem raw_isolated_origin_excludes_complete_axes_parallel_planes (s:PaperSurface)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (atlas:BlowdownRegularAtlas s a l S L) (isolated:S⊆{0})
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (outside:∀ y∉L,∃ U∈𝓝 y,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∉U)
    (plane:∀ x∈L,x 1≠0 → coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ)∈L)
    (parallel:∀ t:ℝ,t≠0 → ∀ v∈atlas.tangentPlane (coordinateToEuclidean (![0,t,0]:Fin 3→ℝ)),v 1=0) :
    False := by
  obtain ⟨x,inL,off⟩:=raw_isolated_origin_blowdown_has_off_plane_limit s horizontal vertical a atlas.positive
    shrinks S L isolated regular outside
  have notS : coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ)∉S := by
    intro h
    have eq : coordinateToEuclidean (![0,x 1,0]:Fin 3→ℝ)=0 := isolated h
    exact off (congrArg (fun z:E3 => z 1) eq)
  exact two_axis_blowdown_no_x2_plane_at_nonzero_regular s horizontal vertical shrinks finer atlas off
    ⟨plane x inL off,notS⟩ (parallel _ off)
end
end TwoAxisHelicoid.Paper
