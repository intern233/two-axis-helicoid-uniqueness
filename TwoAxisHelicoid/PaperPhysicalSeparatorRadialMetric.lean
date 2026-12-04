import TwoAxisHelicoid.PaperPhysicalDiskInteriorCurvature
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.OfContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every actual smooth physical immersion missing zero has the ordinary
pullback metric divided by its squared radius, with the stated exact speed. -/
theorem actual_physical_immersion_has_radial_metric
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (away:∀q,X q≠0)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (geom:∀q v w,g.inner q v w=inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X q v) (mvfderiv 𝓘(ℝ,ℂ) X q w)):
    ∃ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M,
      (∀q v w,rad.inner q v w=(‖X q‖^2)⁻¹*g.inner q v w) ∧
      ∀q v,Real.sqrt (rad.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖:=by
  let u:=fun q=> -Real.log ‖X q‖
  have su:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u:=by
    intro q
    have germ:ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X q):=
      ((contDiffAt_id.norm ℝ (away q)).log (norm_ne_zero_iff.mpr (away q))).neg
    exact germ.contMDiffAt.comp q (sm q)
  let rad:=conformalMetricOfContDiff g u su
  have eq(q:M)(v w:TangentSpace 𝓘(ℝ,ℂ) q):rad.inner q v w=(‖X q‖^2)⁻¹*g.inner q v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log ‖X q‖))*_=(‖X q‖^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (away q)),sq,mul_inv]
  refine ⟨rad,eq,?_⟩
  intro q v
  rw [eq,geom,real_inner_self_eq_norm_sq,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]

theorem PhysicalStableHeightDisk.has_physical_radial_metric {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T):
    ∃ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1),
      ∀q v,Real.sqrt (rad.inner q v v)=‖mvfderiv 𝓘(ℝ,ℂ) (fun z:cm1OpenDisk 1=>Y.X z) q v‖/‖Y.X q‖:=
  (actual_physical_immersion_has_radial_metric _ (euclidean_chart_restriction_smooth _ _ Y.smooth)
    (fun q hz=>by have hp:=Y.positive q q.2;rw [hz,map_zero] at hp;exact lt_irrefl _ hp)
    Y.ordinaryMetric (fun _ _ _=>rfl)).imp (fun _ data=>data.2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_physical_immersion_has_radial_metric
#print axioms TwoAxisHelicoid.Paper.PhysicalStableHeightDisk.has_physical_radial_metric
