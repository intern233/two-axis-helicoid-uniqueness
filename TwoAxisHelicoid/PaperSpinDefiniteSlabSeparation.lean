import TwoAxisHelicoid.PaperSpinExtremumLocalParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- In a compact band across a definite Morse critical level, the portion in
the Morse chart lies in one compact disk disjoint from the compact exterior. -/
theorem spin_definite_slab_separation {f:Y→ℝ} {h s r R:ℝ} (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (disk:c.target=ball 0 R) (ss:s*s=1) (rp:0<r) (rr:r<R)
    (model : ∀w∈c.source,f w=h+s*(c w).re^2+s*(c w).im^2)
    (ck:IsCompact (f ⁻¹' Icc (h-r^2) (h+r^2))) :
    let K:=f ⁻¹' Icc (h-r^2) (h+r^2) \ c.source
    let L:=c.symm '' closedBall (0:ℂ) r
    IsCompact K ∧ IsCompact L ∧ Disjoint K L ∧ f ⁻¹' Icc (h-r^2) (h+r^2) ⊆ K ∪ L := by
  dsimp only
  have inT : closedBall (0:ℂ) r⊆c.target := disk ▸ closedBall_subset_ball rr
  have inS : c.symm '' closedBall (0:ℂ) r⊆c.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_target (inT hz)
  refine ⟨ck.inter_right c.open_source.isClosed_compl,(isCompact_closedBall (0:ℂ) r).image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono inT),?_,?_⟩
  · exact disjoint_left.mpr (fun _ hk hl=>hk.2 (inS hl))
  · intro w band
    by_cases ws:w∈c.source
    · right
      refine ⟨c w,?_,c.left_inv ws⟩
      change f w∈Icc (h-r^2) (h+r^2) at band
      have radial : f w=h+s*‖c w‖^2 := by rw [model w ws,Complex.sq_norm,Complex.normSq_apply];ring
      have sign : s=1 ∨ s= -1 := by
        have z : (s-1)*(s+1)=0 := by nlinarith
        rcases mul_eq_zero.mp z with H|H
        · left; linarith
        · right; linarith
      rw [radial] at band
      have bound : ‖c w‖^2≤r^2 := by rcases sign with rfl|rfl <;> linarith [band.1,band.2]
      simpa only [mem_closedBall,dist_zero_right] using (show ‖c w‖≤r by nlinarith [norm_nonneg (c w)])
    · exact Or.inl ⟨band,ws⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_definite_slab_separation
