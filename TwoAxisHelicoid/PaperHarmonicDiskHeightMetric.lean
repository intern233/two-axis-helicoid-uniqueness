import TwoAxisHelicoid.PaperHalfspaceDiskCurvature
import TwoAxisHelicoid.PaperHalfspaceHeightMetric
import TwoAxisHelicoid.EuclideanChartNormalEnergy
import TwoAxisHelicoid.PaperHalfspaceLocalPullback

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The physical metric divided by the square of a positive linear
height on a conformal minimal disk has nonpositive curvature. Both the
coefficient and all tangent speeds are computed for the same metric. -/
theorem harmonic_disk_has_nonpositive_height_metric {r:ℝ} {X:ℂ→E3}
    (sm:ContDiffOn ℝ ∞ X (cm1OpenDisk r)) (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r, Function.Injective (fderiv ℝ X z))
    (T:E3→L[ℝ]ℝ) (positive:∀ z∈cm1OpenDisk r,0<T (X z)) :
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk r),
      (∀ (p:cm1OpenDisk r) (v w:ℂ),k.inner p v w=((T (X p))^2)⁻¹*inner ℝ (fderiv ℝ X p v) (fderiv ℝ X p w)) ∧
      (∀ (p:cm1OpenDisk r) (v:TangentSpace 𝓘(ℝ,ℂ) p),Real.sqrt (k.inner p v v)=
        ‖mvfderiv 𝓘(ℝ,ℂ) (fun z:cm1OpenDisk r=>X z) p v‖/T (X p)) ∧
      (∀ (p:cm1OpenDisk r) (v w:TangentSpace 𝓘(ℝ,ℂ) p),
        k.inner p (riemannOp (LeviCivita k) p v w w) v≤0) := by
  let D:=cm1OpenDisk r
  let g:=euclideanChartMetric D X sm reg
  have sx:=euclidean_chart_restriction_smooth D X sm
  let F:=fun p:D=>-Real.log (T (X p))
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ F:=by
    intro p
    have germ:ContDiffAt ℝ ∞ (fun y:E3=>-Real.log (T y)) (X p):=(T.contDiff.contDiffAt.log (positive _ p.2).ne').neg
    exact (germ.contMDiffAt.comp p (sx p) : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ ((fun y:E3=>-Real.log (T y)) ∘ (fun z:D=>X z)) p)
  let k:=conformalMetricOfContDiff g F sf
  have form (p:D) (v w:ℂ) : k.inner p v w=((T (X p))^2)⁻¹*inner ℝ (fderiv ℝ X p v) (fderiv ℝ X p w):=by
    have e:=conformalMetricOfContDiff_inner g F sf p (v:TangentSpace 𝓘(ℝ,ℂ) p) (w:TangentSpace 𝓘(ℝ,ℂ) p)
    refine e.trans ?_
    change Real.exp (2*(-Real.log (T (X p))))*g.inner p v w=_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (positive _ p.2),sq,mul_inv]
    exact congrArg _ (euclideanChartMetric_inner D X sm reg p v w)
  refine ⟨k,form,?_,?_⟩
  · intro p v
    have e:mvfderiv 𝓘(ℝ,ℂ) (fun z:cm1OpenDisk r=>X z) p v=fderiv ℝ X p v:=by
      unfold mvfderiv
      rw [mfderiv_restrict_open,mfderiv_eq_fderiv]
      rfl
    rw [form p v v,real_inner_self_eq_norm_sq,e]
    rw [←div_eq_inv_mul,←div_pow,Real.sqrt_sq (div_nonneg (norm_nonneg _) (positive _ p.2).le)]
  · intro p
    exact intrinsic_leaf_sectional_nonpos_of_gaussian k p
      (harmonic_disk_height_rescaled_gaussian sm harm iso reg T positive k form p).2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_disk_has_nonpositive_height_metric
