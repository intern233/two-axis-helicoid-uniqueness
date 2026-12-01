import TwoAxisHelicoid.FiniteNormalBallLength
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Lift

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Bundle Manifold Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- A short actual curve lifts into the finite exponential ball. Gauss's
lemma confines every partial lift in a compact smaller ball, which
proves continuation without exponential injectivity or completeness. -/
theorem finite_exponential_short_curve_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R L b : ℝ}
    (nonnegativeL : 0≤L) (smallL : L<R) (nonnegativeB : 0≤b)
    (domain : ∀ z∈ball (0:ℂ) R,normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {γ : ℝ → M} (smooth : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 b))
    (start : γ 0=p) (length : riemannianCurveELength g γ 0 b≤ENNReal.ofReal L) :
    ∃ η : ℝ → ℂ,ContDiffOn ℝ 1 η (Icc 0 b) ∧ η 0=0 ∧
      MapsTo η (Icc 0 b) (closedBall (0:ℂ) L) ∧
      ∀ t∈Icc 0 b,framedExpMap g p (η t)=γ t := by
  let F := framedExpMap g p
  have localF := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  have fence {t : ℝ} (ht : t∈Icc 0 b) {η : ℝ → ℂ}
      (lift : isLiftOn F γ (ball (0:ℂ) R) 0 0 t η) : η t∈closedBall (0:ℂ) L := by
    have smoothη := lift.contDiffOn localF (smooth.mono (Icc_subset_Icc le_rfl ht.2))
    have radial := radial_norm_le_actual_curve_length g p ht.1 lift.2.1 smoothη
      (fun s hs => domain _ (lift.2.2 s hs).1)
    have equalLength : riemannianCurveELength g (framedExpMap g p ∘ η) 0 t=
        riemannianCurveELength g γ 0 t := by
      let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
      rw [riemannianCurveELength_eq_pathELength,riemannianCurveELength_eq_pathELength]
      exact Manifold.pathELength_congr (fun s hs => (lift.2.2 s hs).2)
    rw [equalLength] at radial
    have prefixBound : riemannianCurveELength g γ 0 t≤riemannianCurveELength g γ 0 b :=
      lintegral_mono' (Measure.restrict_mono_set volume (Icc_subset_Icc le_rfl ht.2)) (fun _ => le_rfl)
    have estimate := radial.trans (prefixBound.trans length)
    exact mem_closedBall_zero_iff.mpr ((ENNReal.ofReal_le_ofReal_iff nonnegativeL).mp estimate)
  have origin : F 0=γ 0 := by
    rw [start]
    dsimp only [F]
    rw [framedExpMap_apply,map_zero,expMap_zero]
  obtain ⟨η,lift⟩ := isLiftOn.exists_of_compact nonnegativeB isOpen_ball localF smooth.continuousOn
    (mem_ball_self (nonnegativeL.trans_lt smallL)) origin (isCompact_closedBall (0:ℂ) L)
    (closedBall_subset_ball smallL) fence
  refine ⟨η,lift.contDiffOn localF smooth,lift.2.1,?_,fun t ht => (lift.2.2 t ht).2⟩
  intro t ht
  exact fence ht ⟨lift.1.mono (Icc_subset_Icc le_rfl ht.2),lift.2.1,
    fun s hs => lift.2.2 s (Icc_subset_Icc le_rfl ht.2 hs)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_short_curve_lift
