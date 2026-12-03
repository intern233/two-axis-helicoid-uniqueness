import TwoAxisHelicoid.PaperFCSCanonicalDisk
import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.ConformalChartIntrinsicStability
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Pullback.Local

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The real differential of the composed spatial map identifies both
metrics pulled back to a covering disk: the induced first fundamental form
and the reciprocal-radius length factor used in the disk obstruction. -/
theorem covering_disk_physical_metric_identities {N:Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space N]
    (X:N→E3) (sX:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (g radial:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (actual:∀ p v w,g.inner p v w=inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w))
    (scaled:∀ p v w,radial.inner p v w=(‖X p‖^2)⁻¹*g.inner p v w)
    (F:RiemannUnitDisk→N) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (Z:ℂ→E3) (eq:∀ q:RiemannUnitDisk,X (F q)=Z q)
    (smooth:ContDiffOn ℝ ∞ Z unitDiskOpen) (reg:∀ z∈unitDiskOpen,Function.Injective (fderiv ℝ Z z))
    (iso:∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) :
    localPullMetric g F loc=euclideanChartMetric unitDiskOpen Z smooth reg ∧
    ∀ (q:RiemannUnitDisk) (v:ℂ),Real.sqrt ((localPullMetric radial F loc).inner q v v)=
      (‖Z q‖ / ‖fderiv ℝ Z q 1‖)⁻¹*‖v‖ := by
  let k:=localPullMetric g F loc
  have der (q:RiemannUnitDisk) (v:ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X (F q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F q v) = fderiv ℝ Z q v := by
    have same:X ∘ F=(fun p:RiemannUnitDisk=>Z p):=funext eq
    have comp:=mfderiv_comp q ((sX (F q)).mdifferentiableAt (by simp)) (loc.contMDiff.mdifferentiableAt (by simp))
    rw [same,mfderiv_restrict_open,mfderiv_eq_fderiv] at comp
    exact (congrArg (fun D : ℂ→L[ℝ]E3=> D v) comp).symm
  have form (q:RiemannUnitDisk) (v w:ℂ) : k.inner q v w=inner ℝ (fderiv ℝ Z q v) (fderiv ℝ Z q w) := by
    exact (localPullMetric_inner g F loc q v w).trans
      ((actual (F q) _ _).trans (congrArg₂ (inner ℝ) (der q v) (der q w)))
  refine ⟨SmoothRiemannianMetric.ext_inner (fun q v w=> (form q v w).trans (euclideanChartMetric_inner _ Z smooth reg q v w).symm),?_⟩
  intro q v
  have D:=conformal_linear_inner (fderiv ℝ Z q) (iso q q.property).1 (iso q q.property).2 v v
  have same: (localPullMetric radial F loc).inner q v v=(‖fderiv ℝ Z q 1‖*‖v‖/‖Z q‖)^2 := by
    apply (localPullMetric_inner radial F loc q v v).trans
    apply (scaled (F q) _ _).trans
    rw [eq,actual,der q v]
    change (‖Z q‖^2)⁻¹*inner ℝ (fderiv ℝ Z q v) (fderiv ℝ Z q v)=_
    rw [D,real_inner_self_eq_norm_sq]
    ring
  rw [same,Real.sqrt_sq (by positivity)]
  rw [inv_div]
  ring

end TwoAxisHelicoid.Paper
