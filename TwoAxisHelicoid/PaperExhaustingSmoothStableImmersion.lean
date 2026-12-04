import TwoAxisHelicoid.PaperExhaustingPhysicalExponentialBounds
import TwoAxisHelicoid.PaperStableSmoothPhysicalLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Manifold Bundle Topology Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : LocallyCompactSpace (cm1OpenDisk 1) := (cm1OpenDisk 1).isOpen.locallyCompactSpace
private local instance : SigmaCompactSpace (cm1OpenDisk 1) := by infer_instance

/-- The original pointed stable disks converge, on the given ultrafilter and
in their true height exponential parametrizations, to an everywhere regular
smooth positive immersion satisfying the full ordinary Jacobi inequality. -/
theorem exhausting_physical_disks_have_smooth_stable_immersion_limit {ι : Type} [Nonempty ι]
    (l : Ultrafilter ι) {T : E3 →L[ℝ] ℝ} (unit : ‖T‖≤1) (Y : ι→PhysicalClosedHeightDisk T)
    (esc : ∀ F : Set E3, IsCompact F → F⊆{v : E3 | 0<T v} → ∀ᶠ j in (l : Filter ι),
      ∀ w : closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p : ι→cm1OpenDisk 1) {C : Set E3} (kc : IsCompact C) (ci : C⊆{v : E3 | 0<T v})
    (anchor : ∀ j, (Y j).X (p j)∈C) :
    let Z := fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)
    ∃ W : ℂ→E3, ContDiff ℝ ∞ W ∧ TendstoLocallyUniformly Z W (l : Filter ι) ∧
      (∀ n : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ n (Z j)) (iteratedFDeriv ℝ n W) (l : Filter ι)) ∧
      (∀ z, 0<T (W z)) ∧ (∀ z, Injective (fderiv ℝ W z)) ∧
      ∃ g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ, (∀ z v w, g.inner z v w=inner ℝ (fderiv ℝ W z v) (fderiv ℝ W z w)) ∧
        ∀ u : ℂ→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
          0 ≤ intrinsicJacobiEnergy g (fun z => -2*surfaceGaussianCurvature g z) u := by
  let Z := fun j => (Y j).toPhysicalStableHeightDisk.inExponentialCoordinates (p j)
  have est (R : ℝ) (rp : 0<R) := exhausting_physical_disks_have_all_exponential_bounds (l : Filter ι) unit Y esc p kc ci anchor rp
  obtain ⟨W,sw,limit,jets⟩ := smooth_pointed_limit_of_eventual_jet_bounds l Z (by
    intro R rp
    obtain ⟨d,dp,h⟩ := (est R rp).1
    exact h.mono (fun j hj z hz => (hj _ hz).1)) (fun n R rp => (est R rp).2 n)
  have compactJets (K : Set ℂ) (hk : IsCompact K) (n : ℕ) :=
    tendstoLocallyUniformly_iff_forall_isCompact.mp (jets n) K hk
  have each (z : ℂ) : 0<T (W z) ∧ Injective (fderiv ℝ W z) := by
    obtain ⟨d,dp,law⟩ := (est (‖z‖+1) (by positivity)).1
    have hz : z ∈ ball (0:ℂ) (‖z‖+1) := by simp
    have pos := (T.continuous.continuousAt (x:=W z)).tendsto.comp ((limit.tendstoLocallyUniformlyOn (s:=univ)).tendsto_at (mem_univ z))
    have dcv := compact_uniform_values_of_zero_jets (compact_uniform_jets_of_first_derivatives (compactJets {z} (isCompact_singleton)) 0)
    have point := dcv.tendsto_at (mem_singleton z)
    refine ⟨dp.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds pos (law.mono (fun j hj => (hj z hz).2.1))),?_⟩
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have ev : Continuous (fun A : ℂ→L[ℝ]E3 => A v) := continuous_id.clm_apply continuous_const
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((continuous_norm.comp ev).continuousAt.tendsto.comp point) (law.mono (fun j hj => (hj z hz).2.2 v))
    change d*‖v‖≤‖fderiv ℝ W z v‖ at h
    rw [show fderiv ℝ W z v=0 from hv,norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h dp) (norm_nonneg _))
  refine ⟨W,sw,limit,jets,fun z => (each z).1,fun z => (each z).2,?_⟩
  apply regular_smooth_limit_of_physical_stable_disks_is_stable (l:Filter ι) (fun j => (Y j).toPhysicalStableHeightDisk)
    (fun j => framedExpMap (Y j).heightMetric (p j)) _ sw (fun z => (each z).2) compactJets
  intro R rp
  have ne : C.Nonempty := ⟨_,anchor (Classical.choice inferInstance)⟩
  have cb := exhausting_closed_disks_have_compact_height_balls (l:Filter ι) unit Y esc p kc ne ci anchor rp.le
  exact cb.mono (fun j hj => (finite_exponential_metric_data _ _ isOpen_ball
    (fun _ hw => framed_exp_domain_of_compact_distance_ball _ _ hj hw) (Y j).sectional).2.2.2.2)

#print axioms exhausting_physical_disks_have_smooth_stable_immersion_limit
end TwoAxisHelicoid.Paper

