import TwoAxisHelicoid.PaperMetricInsideShortBall
import TwoAxisHelicoid.PaperActualLeafCauchyEnds
import TwoAxisHelicoid.PaperActualIsolatedLeafRadialCompleteness
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single compact reciprocal-radius unit ball traps the closed intrinsic
quarter-radius ball in a compact radial ball. Only nonexpansion of the
spatial immersion and its actual conformal metric coefficient enter. -/
theorem induced_closed_quarter_ball_compact_of_single_radial_ball {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M] [SigmaCompactSpace M]
    (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (X:M→E3)
    (nonexpand:letI:=intrinsicSurfaceMetric g; LipschitzWith 1 X)
    (form:∀ u v w,k.inner u v w=(‖X u‖^2)⁻¹*g.inner u v w)
    (p:M) (nz:X p≠0)
    (compact:IsCompact {q|riemannianEDistOf k p q≤ENNReal.ofReal 1}) :
    IsCompact {q | riemannianEDistOf g p q≤ENNReal.ofReal (‖X p‖/4)} := by
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  let r:=‖X p‖
  have rp:0<r:=norm_pos_iff.mpr nz
  have dom:∀ u,edist (X p) (X u)≤riemannianEDistOf g p u:=by
    let _:=intrinsicSurfaceMetric g
    intro u
    simpa only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using nonexpand p u
  apply compact.of_isClosed_subset
    (intrinsic_surface_closed_ball_isClosed g p (by positivity : 0≤‖X p‖/4))
  intro q hq
  change riemannianEDistOf k p q≤ENNReal.ofReal 1
  have sh:riemannianEDistOf g p q<ENNReal.ofReal (r/2):=
    lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0≤r/4)).2 (by linarith))
  have bd (u:M) (near:riemannianEDistOf g p u<ENNReal.ofReal (r/2)) (v:TangentSpace 𝓘(ℝ,ℂ) u) :
      Real.sqrt (k.inner u v v)≤(2/r)*Real.sqrt (g.inner u v v) := by
    have distlt:dist (X p) (X u)<r/2:=by
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp
      rw [←edist_dist]
      exact (dom u).trans_lt near
    have rad:r/2<‖X u‖:=by
      have triangle:=norm_sub_norm_le (X p) (X u)
      rw [dist_eq_norm] at distlt
      dsimp only [r] at *
      linarith
    rw [form,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _≤(r/2)⁻¹:=inv_anti₀ (half_pos rp) rad.le
      _=2/r:=by rw [inv_div]
  have h:=metric_compares_inside_short_ball g k p q (by positivity : 0≤2/r) sh bd
  have one:(2/r)*(r/2)=1:=by field_simp
  rwa [one] at h

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.induced_closed_quarter_ball_compact_of_single_radial_ball
