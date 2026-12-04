import TwoAxisHelicoid.PaperStatements
import TwoAxisHelicoid.PaperIntrinsicLipschitzShortPaths
import TwoAxisHelicoid.PaperIntrinsicSeparatorBoundaryDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian

/-- A genuine curve in the parametrizing surface with a bound on its
ambient Lipschitz speed over the unit time interval. -/
def HasShortPhysicalPath {M:Type*}[TopologicalSpace M](X:M→E3)(p q:M)(R:ℝ):Prop:=
  ∃γ:Path p q,∃K:ℝ≥0,(K:ℝ)≤R ∧ LipschitzWith K (X ∘ γ)

theorem HasShortPhysicalPath.dist_le {M:Type*}[TopologicalSpace M]{X:M→E3}{p q:M}{R:ℝ}
    (h:HasShortPhysicalPath X p q R):dist (X q) (X p)≤R:=by
  obtain ⟨γ,K,cap,lip⟩:=h
  have eq:dist (1:unitInterval) 0=1:=by change dist (1:ℝ) 0=1;simp
  simpa only [comp_apply,Path.target,Path.source,eq,mul_one] using (lip.dist_le_mul (1:unitInterval) 0).trans (by rw [eq,mul_one];exact cap)

/-- Distances strictly below a given radius in the actual induced
Riemannian metric yield physical curves on the same surface. -/
theorem has_short_physical_path_of_intrinsic_distance
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][T2Space M][PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(X:M→E3)(sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (metric:∀(q:M)(v:TangentSpace 𝓘(ℝ,ℂ) q),inner ℝ (mvfderiv 𝓘(ℝ,ℂ) X q v) (mvfderiv 𝓘(ℝ,ℂ) X q v)=g.inner q v v)
    (p q:M){R:ℝ}(rp:0<R)(near:riemannianEDistOf g p q<ENNReal.ofReal R):HasShortPhysicalPath X p q R:=by
  let _:=intrinsicSurfaceMetric g
  have dt:dist p q<R:=by
    have h:edist p q<ENNReal.ofReal R:=by rw [intrinsicSurfaceMetric_edist];exact near
    rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff rp] at h
  obtain ⟨γ,K,cap,lip⟩:=intrinsicSurfaceMetric_short_lipschitz_paths g p q R dt
  have one:LipschitzWith 1 X:=by
    intro a b
    rw [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist]
    exact isometric_immersion_edist_le_pullback g sm metric a b
  exact ⟨γ,K,cap.le,by simpa only [one_mul] using one.comp lip⟩

/-- Distance scaling by a fixed factor scales the speed bound of the
very same curve in the manifold. -/
theorem HasShortPhysicalPath.of_dist_scale {M:Type*}[TopologicalSpace M]{X Y:M→E3}{p q:M}{R d:ℝ}
    (dp:0<d)(scale:∀x z,dist (X x) (X z)=d*dist (Y x) (Y z))(path:HasShortPhysicalPath Y p q R):
    HasShortPhysicalPath X p q (d*R):=by
  obtain ⟨γ,K,cap,lip⟩:=path
  let C:ℝ≥0:=⟨d*(K:ℝ),mul_nonneg dp.le K.coe_nonneg⟩
  refine ⟨γ,C,mul_le_mul_of_nonneg_left cap dp.le,LipschitzWith.of_dist_le_mul ?_⟩
  intro a b
  change dist (X (γ a)) (X (γ b))≤(d*(K:ℝ))*dist a b
  rw [scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lip.dist_le_mul a b) dp.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.has_short_physical_path_of_intrinsic_distance
#print axioms TwoAxisHelicoid.Paper.HasShortPhysicalPath.of_dist_scale
