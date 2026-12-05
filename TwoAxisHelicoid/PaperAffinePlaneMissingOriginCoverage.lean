import TwoAxisHelicoid.PaperFlatProjectionCoversPuncturedPlane
import TwoAxisHelicoid.PaperSingleProperProjectionEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

/-- A local plane projection covers every nonzero physical point in its plane
if the only possible missing intrinsic endpoints have spatial limit zero.
In particular, a translated plane that misses zero is entirely covered. -/
theorem plane_image_contains_every_nonzero_point_of_only_missing_origin
    {M : Type*} [MetricSpace M] [Nonempty M] (X : M → E3)
    {n : E3} (un : ‖n‖ = 1) (d : ℝ) (plane : ∀ p, inner ℝ n (X p) = d)
    (only : ∀ u : ℕ → M, CauchySeq u → (¬ ∃ m,Tendsto u atTop (𝓝 m)) →
      Tendsto (X ∘ u) atTop (𝓝 0)) {K : ℝ≥0}
    (loc : IsLocalHomeomorph (concentrationPlaneProjection un ∘ X))
    (lip : ∀ p r (g : PointedProjectionDisk (concentrationPlaneProjection un ∘ X) p r),
        LipschitzOnWith K g.lift (ball (concentrationPlaneProjection un (X p)) r)) :
    ∀ y : E3, y ≠ 0 → inner ℝ n y = d → y ∈ range X := by
  let proj := concentrationPlaneProjection un
  let F := proj ∘ X
  intro y nz hy
  have result : proj y ∈ range F := by
    by_cases off : proj y ≠ 0
    · apply flat_projection_range_contains_punctured_plane loc lip 0 _ off
      intro u cu miss
      have conv := (proj.continuous.tendsto (0:E3)).comp (only u cu miss)
      rw [map_zero] at conv
      exact conv
    · have zero : proj y = 0 := not_ne_iff.mp off
      have nonzero : d ≠ 0 := by
        intro dz
        apply nz
        apply plane_projection_and_height_separate_points un
        · rw [map_zero,zero]
        · calc
            _ = inner ℝ n y := real_inner_comm _ _
            _ = 0 := hy.trans dz
            _ = _ := by simp
      let p : M := Classical.choice ‹Nonempty M›
      let R := dist (proj y) (F p) + 1
      have existsDisk : Nonempty (PointedProjectionDisk F p R) := by
        by_contra fail
        obtain ⟨r,_,_,g,z,_,cu,miss,_⟩ := maximal_projection_has_missing_radial_end loc p fail (lip p)
        let u := g.lift ∘ diskRadialApproach (F p) z
        have conv := only u cu miss
        have height : Tendsto (fun _ : ℕ => d) atTop (𝓝 (inner ℝ n (0:E3))) := by
          exact (((innerSL ℝ n).continuous.tendsto (0:E3)).comp conv).congr (fun k => plane (u k))
        exact nonzero (by simpa using tendsto_nhds_unique (tendsto_const_nhds (x:=d)) height)
      obtain ⟨g⟩ := existsDisk
      have inside : proj y ∈ ball (F p) R := by change dist _ _ < dist _ _ + 1; linarith
      exact ⟨g.lift (proj y),g.right_inv _ inside⟩
  obtain ⟨p,hp⟩ := result
  refine ⟨p,plane_projection_and_height_separate_points un hp ?_⟩
  calc
    _ = inner ℝ n (X p) := real_inner_comm _ _
    _ = inner ℝ n y := (plane p).trans hy.symm
    _ = _ := real_inner_comm _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.plane_image_contains_every_nonzero_point_of_only_missing_origin
