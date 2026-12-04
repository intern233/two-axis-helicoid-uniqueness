import TwoAxisHelicoid.PaperCompactWiseRadialDistanceComparison
import TwoAxisHelicoid.PaperActualLeafRadialMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- Local tangent control on each intrinsic ball bounds the actual
Euclidean parameter of every point there, by integrating along one
near-minimizing path entirely inside the larger intrinsic ball. -/
theorem bounded_parameter_of_intrinsic_ball_tangent_control
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (R B:ℝ≥0)
    (bound:∀z:ℂ,riemannianEDistOf g 0 z≤R → ∀v:ℂ,‖v‖≤B*Real.sqrt (g.inner z v v))
    {z:ℂ} (near:riemannianEDistOf g 0 z<R) : ‖z‖≤(B:ℝ)*R:=by
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):ℂ→Type _) :=⟨g.toRiemannianMetric⟩
  obtain ⟨γ,g0,g1,sm,short,_,_⟩:=Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
    (show Manifold.riemannianEDist 𝓘(ℝ,ℂ) 0 z<R from near) (zero_lt_one : (0:ℝ)<1)
  have short':riemannianCurveELength g γ 0 1≤R:=by rw [riemannianCurveELength_eq_pathELength];exact short.le
  have inBall(t:ℝ)(ht:t∈Icc 0 1):riemannianEDistOf g 0 (γ t)≤R:=
    (Manifold.riemannianEDist_le_pathELength sm.contMDiffOn g0 rfl ht.1).trans ((Manifold.pathELength_mono le_rfl ht.2).trans short.le)
  have len:‖γ 1-γ 0‖ₑ≤(B:ℝ≥0∞)*riemannianCurveELength g γ 0 1:=by
    apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (contMDiff_iff_contDiff.mp sm).contDiffOn zero_le_one).trans
    unfold riemannianCurveELength
    rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have der:(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1:ℂ)=deriv γ t:=by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜:=ℝ) (f:=γ) (x:=t)
    have le:‖deriv γ t‖≤(B:ℝ)*riemannianCurveSpeed g γ t:=by
      unfold riemannianCurveSpeed
      rw [der]
      exact bound _ (inBall t ht) (deriv γ t)
    rw [←ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal le).trans_eq
    exact (ENNReal.ofReal_mul B.2).trans (congrArg (fun x:ℝ≥0∞=>x*ENNReal.ofReal (riemannianCurveSpeed g γ t)) (show ENNReal.ofReal (B:ℝ)=(B:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal))
  have total:=len.trans (mul_le_mul_right short' (B:ℝ≥0∞))
  rw [g0,g1,sub_zero,←ofReal_norm,←ENNReal.coe_mul] at total
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top total).trans_eq (by simp) |>.trans' (by rw [ENNReal.toReal_ofReal (norm_nonneg _)])

set_option backward.isDefEq.respectTransparency false in
private theorem complete_of_compact_centered_intrinsic_balls
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p:M)
    (captured:∀R:ℝ≥0,∃K:Set M,IsCompact K ∧ {z|riemannianEDistOf g p z≤R}⊆K):
    DifferentialGeometry.RiemannianMetricComplete g:=by
  let _ := intrinsicSurfaceMetric g
  have base(R:ℝ≥0):IsCompact (closedBall p R):=by
    obtain ⟨K,kc,cap⟩:=captured R
    apply kc.of_isClosed_subset isClosed_closedBall
    apply (intrinsicSurfaceMetric_closedBall g p R.2).subset.trans
    intro z hz
    exact cap (LE.le.trans_eq hz (show ENNReal.ofReal (R:ℝ)=(R:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal))
  let _:ProperSpace M:=⟨fun z r=>by
    let R:ℝ≥0:=Real.toNNReal (max 0 (r+dist z p))
    apply (base R).of_isClosed_subset isClosed_closedBall
    intro w hw
    exact (dist_triangle w z p).trans (by
      change dist w z+dist z p ≤ (R:ℝ)
      rw [show (R:ℝ)=max 0 (r+dist z p) from Real.coe_toNNReal _ (le_max_left ..)]
      exact (add_le_add_left (show dist w z≤r from hw) (dist z p)).trans (le_max_right ..))⟩
  exact ⟨inferInstanceAs (CompleteSpace M)⟩

/-- Relatively compact intrinsic balls centered at a single point give
completeness of the genuine Riemannian metric topology. -/
theorem planar_metric_complete_of_bounded_radial_balls
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (bounded:∀R:ℝ≥0,∃b:ℝ,∀z:ℂ,riemannianEDistOf g 0 z≤R → ‖z‖≤b):
    DifferentialGeometry.RiemannianMetricComplete g:=by
  have captured(R:ℝ≥0):∃K:Set ℂ,IsCompact K ∧ {z|riemannianEDistOf g 0 z≤R}⊆K:=by
    obtain ⟨b,inside⟩:=bounded R
    exact ⟨closedBall (0:ℂ) b,isCompact_closedBall _ _,fun z hz=>by rw [mem_closedBall_zero_iff]; exact inside z hz⟩
  exact complete_of_compact_centered_intrinsic_balls g 0 captured

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_parameter_of_intrinsic_ball_tangent_control
#print axioms TwoAxisHelicoid.Paper.planar_metric_complete_of_bounded_radial_balls
