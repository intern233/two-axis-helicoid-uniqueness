import TwoAxisHelicoid.PaperExhaustingDisksUniformCurvature
import TwoAxisHelicoid.PaperFiniteGaussUniformJets
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.FiniteExponentialMetric

noncomputable section
set_option maxHeartbeats 700000
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
  [PreconnectedSpace M] [SigmaCompactSpace M]

/-- Uniform Gauss coordinates on a physical minimal immersion at a bounded-curvature scale. Only an intrinsic ball about the marked point needs to be compact. -/
theorem immersed_gauss_coordinate_of_compact_ball_and_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p:M) {a R:ℝ}
    (ap:0<a) (_rp:0<R) (large:(1:ℝ)≤a*R)
    (compact:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (2*R)})
    (bounded:∀ q:M,riemannianEDistOf g p q≤ENNReal.ofReal R →
       surfaceCurvatureScale Y q≤2*a) :
    ∃ (F:ℂ→M) (G:ℂ→ℂ),F 0=p ∧
      (∀ z∈ball (0:ℂ) (1/4096),IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
      AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      ∀ z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧
       HasFDerivAt (fun z=>a • (Y (F z)-Y p))
         (nullRealDerivative (finiteGaussTriple (G z) 1)) z := by
  let Z:M→Fin 3→ℝ:=fun q=>a • (Y q-Y p)
  let k:=scaleMetric (a^2) (sq_pos_of_pos ap) g
  have compactK:IsCompact {q|riemannianEDistOf k p q≤ENNReal.ofReal (3*(1/32))}:=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed k p (by norm_num))
      (scaled_intrinsic_surface_ball_subset g p ap (by nlinarith : 3*(1/32:ℝ)≤a*(2*R)))
  have dom (z:ℂ)(hz:z∈ball 0 (3*(1/32):ℝ)):=framed_exp_domain_of_compact_distance_ball k p compactK hz
  have smoothZ:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3→ℝ) ∞ Z:=
    (show ContDiff ℝ ∞ (fun v:Fin 3→ℝ=>a • (v-Y p)) from
      (contDiff_id.sub contDiff_const).const_smul a).contMDiff.comp smooth
  have regZ (x:M):RegularImmersionChart Z (chartAt ℂ x):=
    regular_chart_positive_dilation (regular x) ap _
  have minZ (x:M):coordinateMeanCurvature (Z ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0:=
    coordinate_minimal_dilation_translation ap.ne' _ (minimal x)
  have negK:=surface_nonpositive_curvature_scale g (sq_pos_of_pos ap) nonpositive
  have curvZ (z:ℂ) (hz:z∈ball (0:ℂ) (1/32)):surfaceCurvatureScale Z (framedExpMap k p z)≤2:=by
    have small:=finite_exponential_distance_le_norm k p dom (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32)) hz)
    have mz:‖z‖≤1/32:=by simpa only [mem_ball_zero_iff] using (mem_ball_zero_iff.mp hz).le
    have hh:=scaled_intrinsic_surface_ball_subset g p ap (by linarith : (1:ℝ)/32≤a*R) (small.trans (ENNReal.ofReal_le_ofReal mz))
    exact (positive_surface_dilation_curvature regular minimal ap (Y p) _).trans_le ((div_le_iff₀ ap).mpr (bounded _ hh))
  obtain ⟨Φ,G,zero,src,an,form⟩:=finite_bounded_immersed_gauss_chart k smoothZ
    (positive_surface_dilation_metric g smooth isometric ap (Y p))
    regZ minZ p dom negK curvZ
  let F:=framedExpMap k p ∘ Φ
  have F0:F 0=p:=by
    change framedExpMap k p (Φ 0)=p
    rw [zero,framedExpMap_apply,map_zero,expMap_zero]
  have loc (z:ℂ) (hz:z∈ball (0:ℂ) (1/4096)):IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z:=by
    have Φz:=Φ.isLocalDiffeomorphAt _ _ _ (src ▸ hz)
    have ez:=(finite_exponential_metric_data k p isOpen_ball dom negK).2.2.2.2 ⟨Φ z,
      ball_subset_ball (by norm_num : (1:ℝ)/64≤3*(1/32)) (form z hz).1⟩
    exact IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=M) Φz ez
  exact ⟨F,G,F0,loc,an,fun z hz=> (form z hz).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersed_gauss_coordinate_of_compact_ball_and_curvature
