import TwoAxisHelicoid.PaperSmoothLimitMeanCurvature
import TwoAxisHelicoid.PaperPlaneParameterSeparatorObstruction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : LocallyCompactSpace (cm1OpenDisk 1) := (cm1OpenDisk 1).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace (cm1OpenDisk 1) := by infer_instance

/-- Compactness of the real disk exhaustion gives minimality of the
limiting immersion in the same pointed coordinates as the Jacobi inequality. -/
theorem exhausting_physical_stable_limit_is_minimal {ι : Type} [Nonempty ι] (l : Filter ι) [l.NeBot]
    {T : E3→L[ℝ]ℝ} (unit : ‖T‖≤1) (Y : ι→PhysicalClosedHeightDisk T)
    (esc : ∀ F : Set E3, IsCompact F → F⊆{v : E3 | 0<T v} → ∀ᶠ j in l,
      ∀ w : closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p : ι→cm1OpenDisk 1) {C : Set E3} (kc : IsCompact C) (ci : C⊆{v : E3 | 0<T v})
    (anchor : ∀ j, (Y j).X (p j)∈C) {W : ℂ→E3} (sw : ContDiff ℝ ∞ W)
    (lim : ∀ n : ℕ, TendstoLocallyUniformly
      (fun j => iteratedFDeriv ℝ n ((Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j))) (iteratedFDeriv ℝ n W) l) :
    ∀ z, coordinateMeanCurvature (surfaceCartesianEquiv ∘ W) z=0 := by
  apply physical_pointed_limit_has_zero_mean l (fun j => (Y j).toPhysicalStableHeightDisk)
    (fun j => framedExpMap (Y j).heightMetric (p j)) _ sw
    (fun K c n => tendstoLocallyUniformly_iff_forall_isCompact.mp (lim n) K c)
  intro R rp
  have ne : C.Nonempty := ⟨_,anchor (Classical.choice inferInstance)⟩
  have cb := exhausting_closed_disks_have_compact_height_balls l unit Y esc p kc ne ci anchor rp.le
  exact cb.mono (fun j hj z hz => (contMDiffAt_framedExpMap _ _ (framed_exp_domain_of_compact_distance_ball _ _ hj hz)).contMDiffWithinAt)

#print axioms exhausting_physical_stable_limit_is_minimal
end TwoAxisHelicoid.Paper

