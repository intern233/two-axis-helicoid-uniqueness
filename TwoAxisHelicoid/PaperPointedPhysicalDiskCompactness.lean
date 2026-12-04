import TwoAxisHelicoid.PaperPhysicalExponentialSpeed
import TwoAxisHelicoid.PaperPointedJetCompactness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology ContDiff Manifold ENNReal
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- Bounds on a fixed parameter ball come from compactly trapped physical
positions and the intrinsic curvature of the actual disks. -/
theorem pointed_exponential_disk_uniform_bounds {ι : Type*} {T : E3 →L[ℝ] ℝ} (unit : ‖T‖ ≤ 1)
    {l : Filter ι} [l.NeBot] (Y : ι → PhysicalStableHeightDisk T) (p : ι → cm1OpenDisk 1)
    {A : Set E3} (ka : IsCompact A) (apos : A⊆{y | 0<T y}) (anchor : ∀ᶠ j in l, (Y j).X (p j)∈A)
    {R κ : ℝ} (rp : 0<R) (hk : 0≤κ)
    (good : ∀ᶠ j in l,
      IsCompact {q | riemannianEDistOf (Y j).heightMetric (p j) q ≤ ENNReal.ofReal (3*R)} ∧
      ∀ q, riemannianEDistOf (Y j).heightMetric (p j) q ≤ ENNReal.ofReal R →
        -κ^2 ≤ surfaceGaussianCurvature (Y j).heightMetric q) :
    ∃ a B : ℝ, 0<a ∧ 0≤B ∧ ∀ᶠ j in l, ∀ z∈ball (0:ℂ) R,
      let F := (Y j).inExponentialCoordinates (p j)
      a ≤ T (F z) ∧ ‖F z‖ ≤ B ∧ ContDiffAt ℝ ∞ F z ∧ ‖fderiv ℝ F z‖ ≤ B ∧
      ∀ v, a*‖v‖ ≤ ‖fderiv ℝ F z v‖ := by
  let _ : PreconnectedSpace (cm1OpenDisk 1) := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected
  obtain ⟨i, hi⟩ := anchor.exists
  obtain ⟨K,kc,ki,trap⟩ := exists_compact_trapping_height_metric_balls T unit ka ⟨_,hi⟩ apos R
  have trapped : ∀ᶠ j in l, ∀ z ∈ ball (0:ℂ) R, (Y j).inExponentialCoordinates (p j) z ∈ K := by
    filter_upwards [anchor,good] with j hj h z hz
    let g := (Y j).heightMetric
    have hz' : z∈ball (0:ℂ) (3*R) := ball_subset_ball (by linarith : R≤3*R) hz
    have d := finite_exponential_distance_le_norm g (p j)
      (fun _ hw => framed_exp_domain_of_compact_distance_ball g (p j) h.1 hw) hz'
    exact trap g (fun q : cm1OpenDisk 1 => (Y j).X q)
      ((euclidean_chart_restriction_smooth _ _ (Y j).smooth).of_le (by simp))
      (fun q => (Y j).positive _ q.2) (Y j).speed _ hj _
      (d.trans (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le)) rp.le
  obtain ⟨i,hi⟩ := trapped.exists
  have neK : K.Nonempty := ⟨_, hi 0 (mem_ball_self rp)⟩
  obtain ⟨u,hu,small⟩ := kc.exists_isMinOn neK T.continuous.continuousOn
  obtain ⟨v,hv,large⟩ := kc.exists_isMaxOn neK T.continuous.continuousOn
  obtain ⟨w,_,normB⟩ := kc.exists_isMaxOn neK (continuous_norm (E := E3)).continuousOn
  let B := max ‖w‖ (T v * Real.exp (κ*R))
  refine ⟨T u, B,ki hu,(norm_nonneg _).trans (le_max_left _ _),?_⟩
  filter_upwards [trapped,good] with j hj hg z hz
  let F := (Y j).inExponentialCoordinates (p j)
  have fz : F z∈K := hj z hz
  obtain ⟨sm,sp⟩ := (Y j).exponential_speed_comparison (p j) rp hk hg.1 hg.2 hz
  refine ⟨small fz,(normB fz).trans (le_max_left _ _),sm,?_,fun d =>
    (mul_le_mul_of_nonneg_right (small fz) (norm_nonneg d)).trans (sp d).1⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (le_max_left _ _))
  intro d
  calc
    _ ≤ T (F z) * (Real.exp (κ*R) * ‖d‖) := (sp d).2
    _ = (T (F z)*Real.exp (κ*R))*‖d‖ := (mul_assoc ..).symm
    _ ≤ B*‖d‖ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (large fz) (Real.exp_pos _).le).trans (le_max_right _ _)) (norm_nonneg _)

/-- A common-filter actual physical limit lying in the strict halfspace.
A local height lower bound survives even though the initial compactness
hypothesis only controls the anchors. -/
theorem pointed_exponential_disks_have_positive_limit {ι : Type*} {T : E3 →L[ℝ] ℝ} (unit : ‖T‖≤1)
    (l : Ultrafilter ι) (Y : ι → PhysicalStableHeightDisk T) (p : ι → cm1OpenDisk 1)
    {A : Set E3} (ka : IsCompact A) (apos : A⊆{y | 0<T y})
    (anchor : ∀ᶠ j in (l : Filter ι), (Y j).X (p j)∈A)
    (good : ∀ R : ℝ, 0<R → ∃ κ : ℝ, 0≤κ ∧ ∀ᶠ j in (l : Filter ι),
      IsCompact {q | riemannianEDistOf (Y j).heightMetric (p j) q ≤ ENNReal.ofReal (3*R)} ∧
      ∀ q, riemannianEDistOf (Y j).heightMetric (p j) q ≤ ENNReal.ofReal R →
        -κ^2 ≤ surfaceGaussianCurvature (Y j).heightMetric q) :
    ∃ F : ℂ → E3, TendstoLocallyUniformly (fun j => (Y j).inExponentialCoordinates (p j)) F (l : Filter ι) ∧
      ∀ z, 0 < T (F z) := by
  choose κ hκ h using good
  have data (R : ℝ) (rp : 0<R) := pointed_exponential_disk_uniform_bounds unit Y p ka apos anchor rp (hκ R rp) (h R rp)
  obtain ⟨F,lim⟩ := locally_uniform_limit_of_eventual_C1_bounds l (fun j => (Y j).inExponentialCoordinates (p j))
    (by
      intro R rp
      obtain ⟨a,B,_,hB,h⟩ := data R rp
      exact ⟨B,hB,h.mono fun j hj z hz => ⟨(hj z hz).2.1,(hj z hz).2.2.1.differentiableAt (by simp),(hj z hz).2.2.2.1⟩⟩)
  refine ⟨F,lim,fun z => ?_⟩
  obtain ⟨a,_,ha,_,h⟩ := data (‖z‖+1) (by positivity)
  have pt := (lim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  exact ha.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds (T.continuous.continuousAt.tendsto.comp pt)
    (h.mono fun j hj => (hj z (by simp)).1))

#print axioms pointed_exponential_disk_uniform_bounds
#print axioms pointed_exponential_disks_have_positive_limit
end TwoAxisHelicoid.Paper
