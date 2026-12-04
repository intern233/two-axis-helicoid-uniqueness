import TwoAxisHelicoid.PaperFiniteBoundedGaussCoordinates
import TwoAxisHelicoid.PaperPhysicalDiskInteriorCurvature
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.PaperNormalizedIntrinsicPath

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuinely local compactness assumption on one spatial unit ball
suffices to construct a bounded holomorphic Gauss disk on an immersed
minimal surface, retaining the original center curvature exactly. -/
theorem local_compact_physical_gauss_chart
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M][T2Space M][SigmaCompactSpace M][PreconnectedSpace M][T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(Y:M→Fin 3→ℝ)(p:M)
    (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Y)
    (metric:∀(q:M)(v w:TangentSpace 𝓘(ℝ,ℂ) q),inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) q w)=g.inner q v w)
    (regular:∀q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal:∀q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpos:∀(q:M)(v w:TangentSpace 𝓘(ℝ,ℂ) q),g.inner q (riemannOp (LeviCivita g) q v w w) v≤0)
    (center:Y p=0)(compact:IsCompact {q:M|‖coordinateToEuclidean (Y q)‖≤1})
    (curvature:∀q:M,HasShortPhysicalPath (coordinateToEuclidean ∘ Y) p q (1/32) → surfaceCurvatureScale Y q≤2):
    ∃(f:ℂ→M)(G:ℂ→ℂ),f 0=p ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      (∀z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧ HasFDerivAt (Y ∘ f) (nullRealDerivative (finiteGaussTriple (G z) 1)) z) ∧
      chartCurvatureScale (Y ∘ f) 0=surfaceCurvatureScale Y p:=by
  let Z:=coordinateToEuclidean ∘ Y
  have zsm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ Z:=coordinateToEuclidean.contDiff.contMDiff.comp smooth
  have short:=isometric_immersion_edist_le_pullback g zsm (fun q v=>metric q v v)
  have lift(q:M)(h:riemannianEDistOf g p q≤ENNReal.ofReal (3*(1/32:ℝ))):‖coordinateToEuclidean (Y q)‖≤1:=by
    have d:= (short p q).trans h
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at d
    change dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q))≤_ at d
    rw [center,map_zero,dist_zero_left] at d
    linarith
  have closed:IsClosed {q:M|riemannianEDistOf g p q≤ENNReal.ofReal (3*(1/32:ℝ))}:=
    intrinsic_surface_closed_ball_isClosed g p (by positivity)
  have cc:=compact.of_isClosed_subset closed (fun q h=>lift q h)
  have dom(z:ℂ)(hz:z∈ball (0:ℂ) (3*(1/32))):normalFrame g p z∈expDomain g p:=
    framed_exp_domain_of_compact_distance_ball g p cc hz
  obtain ⟨Φ,G,base,src,an,data⟩:=finite_bounded_immersed_gauss_chart g smooth metric regular minimal p dom nonpos (fun z hz=>by
    have small:=finite_exponential_distance_le_norm g p dom (ball_subset_ball (by norm_num: (1:ℝ)/32 ≤ 3*(1/32)) hz)
    have ed:=small.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0<(1/32:ℝ))).mpr (mem_ball_zero_iff.mp hz))
    exact curvature _ (has_short_physical_path_of_intrinsic_distance g Z zsm (fun q v=>metric q v v) _ _ (by norm_num) ed))
  let f:=framedExpMap g p ∘ Φ
  have f0:f 0=p:=by simp only [f,comp_apply,base,framedExpMap_apply,map_zero,expMap_zero]
  have inside:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have ex0:normalFrame g p (Φ 0)∈expDomain g p:=by rw [base];exact dom _ (mem_ball_self (by norm_num))
  have continuous:ContinuousAt f 0:=(contMDiffAt_framedExpMap g p ex0).continuousAt.comp
    (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds (src ▸ inside)))
  have der(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):HasFDerivAt (Y ∘ f) (nullRealDerivative (finiteGaussTriple (G z) 1)) z:=(data z hz).2.2
  obtain ⟨sm,_,rg⟩:=actual_finite_gauss_primitive_regular isOpen_ball an der
  refine ⟨f,G,f0,an,fun z hz=>⟨(data z hz).2.1,der z hz⟩,?_⟩
  exact (continuous_minimal_parameter_curvature_scale regular minimal isOpen_ball inside continuous
    (fun z hz=>⟨(sm z hz).contDiffAt,(rg z hz).1⟩)).trans (congrArg (surfaceCurvatureScale Y) f0)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_compact_physical_gauss_chart
