import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.HopfRinow.Proper
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ConvexSourceLipschitz
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Distance.Finiteness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology Metric Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- In an actual single disk chart of any complete Riemannian surface the
two distance facts used by the cutoff theorem follow from Hopf--Rinow
and the length bound along a straight segment in that chart. -/
theorem fcs_actual_complete_disk_distance {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (complete : RiemannianMetricComplete g)
    (c : OpenPartialHomeomorph M ℂ) (src : c.source=univ) (tar : c.target=ball (0:ℂ) 1)
    (smooth : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 c.symm c.target)
    {h : ℂ→ℝ} (pos : ∀ z∈c.target, 0<h z)
    (metric : ∀ z∈c.target, ∀ v : ℂ, Real.sqrt (g.inner (c.symm z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm z v))=(h z)⁻¹*‖v‖) :
    let D := fun z => (riemannianEDistOf g (c.symm 0) (c.symm z)).toReal
    (∀ R : ℝ,IsCompact {z : ℂ | z∈ball (0:ℂ) 1 ∧ D z≤R}) ∧
    (∀ x∈ball (0:ℂ) 1, ∀ y∈ball (0:ℂ) 1, ∀ L : ℝ,
      (∀ z∈segment ℝ x y,(h z)⁻¹≤L) → dist (D x) (D y)≤L*dist x y) := by
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  let D := fun z => (riemannianEDistOf g (c.symm 0) (c.symm z)).toReal
  have full (x : M) : x∈c.source := src ▸ mem_univ _
  have finite (p q : M) := riemannianEDistOf_ne_top g p q
  have cont : Continuous c := continuous_iff_continuousAt.mpr (fun x => c.continuousAt (full x))
  constructor
  · intro R
    by_cases posR : 0≤R
    · let K := {x : M | riemannianEDistOf g (c.symm 0) x≤ENNReal.ofReal R}
      have kc : IsCompact K := complete.closedEBall_isCompact (c.symm 0) R
      convert kc.image cont using 1
      ext z
      constructor
      · rintro ⟨u,le⟩
        have zt : z∈c.target := tar ▸ u
        refine ⟨c.symm z,?_,c.right_inv zt⟩
        change riemannianEDistOf g (c.symm 0) (c.symm z)≤ENNReal.ofReal R
        rw [←ENNReal.ofReal_toReal (finite _ (c.symm z))]
        exact ENNReal.ofReal_le_ofReal le
      · rintro ⟨q,small,rfl⟩
        have member := c.map_source (full q)
        rw [tar] at member
        refine ⟨member,?_⟩
        change (riemannianEDistOf g (c.symm 0) (c.symm (c q))).toReal≤R
        rw [c.left_inv (full q)]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top small).trans_eq (ENNReal.toReal_ofReal posR)
    · have empty : {z : ℂ | z∈ball (0:ℂ) 1 ∧ D z≤R}=∅ := eq_empty_iff_forall_notMem.mpr
        (fun _ ⟨_,small⟩ => posR (ENNReal.toReal_nonneg.trans small))
      rw [show {z : ℂ | z∈ball (0:ℂ) 1 ∧ (riemannianEDistOf g (c.symm 0) (c.symm z)).toReal≤R}=∅ from empty]
      exact isCompact_empty
  · intro x hx y hy L localBound
    have xs : x∈segment ℝ x y := left_mem_segment _ _ _
    have ys : y∈segment ℝ x y := right_mem_segment _ _ _
    have su : segment ℝ x y⊆c.target := by rw [tar];exact (convex_ball (0:ℂ) 1).segment_subset hx hy
    have lp := (inv_pos.mpr (pos x (su xs))).trans_le (localBound x xs)
    let C : ℝ≥0 := ⟨L,lp.le⟩
    have est := riemannian_edist_le_on_convex_source g c.open_target smooth su (convex_segment x y)
      (C:=C) (fun z hz v=>by rw [metric z (su hz)];exact mul_le_mul_of_nonneg_right (localBound z hz) (norm_nonneg _)) xs ys
    have upper := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top x y)) est
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,edist_dist,ENNReal.toReal_ofReal dist_nonneg] at upper
    have left := riemannianEDistOf_toReal_triangle g (c.symm 0) (c.symm y) (c.symm x) (finite _ _) (finite _ _)
    have right := riemannianEDistOf_toReal_triangle g (c.symm 0) (c.symm x) (c.symm y) (finite _ _) (finite _ _)
    rw [riemannianEDistOf_comm g (c.symm y) (c.symm x)] at left
    change (riemannianEDistOf g (c.symm x) (c.symm y)).toReal≤L*dist x y at upper
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith

end TwoAxisHelicoid.Paper
