import TwoAxisHelicoid.PaperExhaustingSmoothStableImmersion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The pointwise coefficient in the lower-speed comparison survives on
the limit, including at points whose physical heights are very small. -/
theorem exhausting_physical_limit_height_speed_lower {ι : Type} [Nonempty ι] (l : Filter ι) [l.NeBot]
    {T : E3→L[ℝ]ℝ} (unit : ‖T‖≤1) (Y : ι→PhysicalClosedHeightDisk T)
    (esc : ∀ F : Set E3, IsCompact F → F⊆{v : E3 | 0<T v} → ∀ᶠ j in l,
      ∀ w : closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p : ι→cm1OpenDisk 1) {C : Set E3} (kc : IsCompact C) (ci : C⊆{v : E3 | 0<T v})
    (anchor : ∀ j, (Y j).X (p j)∈C) {W : ℂ→E3}
    (lim : ∀ n : ℕ, TendstoLocallyUniformly
      (fun j => iteratedFDeriv ℝ n ((Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j))) (iteratedFDeriv ℝ n W) l) :
    ∀ z v, T (W z)*‖v‖ ≤ ‖fderiv ℝ W z v‖ := by
  intro z v
  let Z := fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)
  let R := ‖z‖+1
  have rp : 0<R := by dsimp [R]; positivity
  have hz : z∈ball (0:ℂ) R := by simp [R]
  have ne : C.Nonempty := ⟨_,anchor (Classical.choice inferInstance)⟩
  obtain ⟨κ,hκ,curv⟩ := exhausting_closed_disks_have_uniform_height_ball_gaussian_lower_bound l unit Y esc p kc ne ci anchor rp.le
  have cb := exhausting_closed_disks_have_compact_height_balls l unit Y esc p kc ne ci anchor (show 0≤3*R by positivity)
  have cv (n : ℕ) := tendstoLocallyUniformly_iff_forall_isCompact.mp (lim n) {z} isCompact_singleton
  have value := (compact_uniform_values_of_zero_jets (cv 0)).tendsto_at (mem_singleton z)
  have first := (compact_uniform_values_of_zero_jets (compact_uniform_jets_of_first_derivatives cv 0)).tendsto_at (mem_singleton z)
  have ev : Continuous (fun A : ℂ→L[ℝ]E3 => A v) := continuous_id.clm_apply continuous_const
  apply le_of_tendsto_of_tendsto ((T.continuous.continuousAt.tendsto.comp value).mul_const ‖v‖)
    ((continuous_norm.comp ev).continuousAt.tendsto.comp first)
  filter_upwards [cb,curv] with j hj cj
  exact (((Y j).toPhysicalStableHeightDisk.exponential_speed_comparison (p j) rp hκ hj cj hz).2 v).1

#print axioms exhausting_physical_limit_height_speed_lower
end TwoAxisHelicoid.Paper

