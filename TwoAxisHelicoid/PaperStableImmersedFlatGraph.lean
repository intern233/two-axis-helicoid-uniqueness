import TwoAxisHelicoid.PaperRadialImmersedTangentSlabGraph
import TwoAxisHelicoid.FiniteImmersedGaussChart
import TwoAxisHelicoid.StableInteriorCurvature
import TwoAxisHelicoid.FiniteExponentialDistance
namespace TwoAxisHelicoid.Paper
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- An unbranched stable disk with a compact intrinsic closed ball of radius
`2L` contains a graph of radius `r` above the center tangent plane. Its
vertical excursion is at most `2 C R²/L`; the boundary loop need not lie
in any a priori slab. The graph is part of this very immersion. -/
theorem stable_immersed_constructs_flat_graph (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),inner ℝ
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (p : M) {L R r : ℝ} (Lp : 0<L) (rp : 0<r) (room : 4*r<R)
    (fit : 3*R≤2*L) (inner : R≤L)
    (tilt : (2*universalStableCurvatureConstant/L)*R≤1/2)
    (compact : IsCompact {x | riemannianEDistOf g p x≤ENNReal.ofReal (2*L)}) :
    let X := coordinateToEuclidean ∘ Y
    ∃ (V : E3) (f : normalReferencePlane V → M), ‖V‖=1 ∧ f 0=p ∧
      ∀ u∈ball (0:normalReferencePlane V) r,
        (normalReferencePlane V).orthogonalProjectionOnto (X (f u)-X p)=u ∧
        ContDiffAt ℝ ∞ (X ∘ f) u ∧ |⟪V,X (f u)-X p⟫|≤(2*universalStableCurvatureConstant/L)*R^2 := by
  intro X
  let Z := Y ∘ framedExpMap g p
  let B := 2*universalStableCurvatureConstant/L
  have Bp : 0≤B := by dsimp [B]; have := universalStableCurvatureConstant_ge_one; positivity
  have Rp : 0<R := by linarith
  have dom (w : ℂ) (hw : w∈ball (0:ℂ) (3*R)) : normalFrame g p w∈expDomain g p :=
    framed_exp_domain_of_compact_distance_ball g p compact (ball_subset_ball fit hw)
  have loc (w : ℂ) (hw : w∈ball (0:ℂ) R) := finite_exponential_immersed_coordinate_data
    g smooth isometric regular minimal p Rp dom nonpositive hw
  have est (w : ℂ) (hw : w∈ball (0:ℂ) R) : surfaceCurvatureScale Y (framedExpMap g p w)≤B := by
    apply stable_immersed_inner_ball_curvature g smooth isometric regular minimal nonpositive stable p Lp compact
    exact (finite_exponential_distance_le_norm g p dom (ball_subset_ball (by linarith) hw)).trans
      (ENNReal.ofReal_le_ofReal ((mem_ball_zero_iff.mp hw).le.trans inner))
  have normB (w : ℂ) (hw : w∈ball (0:ℂ) R) (v : ℂ) :
      ‖fderiv ℝ (euclideanUnitChartNormal Z) w v‖≤B*‖coordinateToEuclidean (fderiv ℝ Z w v)‖ := by
    have h := continuous_minimal_parameter_chart_curvature regular minimal (s := framedExpMap g p) (u := w)
      (contMDiffAt_framedExpMap g p (dom w (ball_subset_ball (by linarith) hw))).continuousAt (by
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz
        exact ⟨(loc z hz).1,(loc z hz).2.1⟩) v
    exact h.trans_le (mul_le_mul_of_nonneg_right (est w hw) (norm_nonneg _))
  have speed (w : ℂ) (hw : w∈ball (0:ℂ) R) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖coordinateToEuclidean (fderiv ℝ Z (t • w) w)‖≤‖w‖ :=
    (finite_exponential_immersion_radial_speed g smooth isometric p
      (dom _ (ball_subset_ball (by linarith) (smul_mem_centered_ball_of_mem_unit_interval hw ht)))).le
  obtain ⟨unit,s,zero,graph⟩ := radial_immersed_tangent_slab_graph rp room Bp tilt
    (fun z hz => ⟨(loc z hz).1,(loc z hz).2.1⟩) normB speed
    (fun z hz v => finite_exponential_immersion_speed_lower g smooth isometric p Rp dom nonpositive hz v)
  have start : framedExpMap g p 0=p := by rw [framedExpMap_apply,map_zero,expMap_zero]
  refine ⟨euclideanUnitChartNormal Z 0,framedExpMap g p ∘ s,unit,by rw [comp_apply,zero,start],?_⟩
  intro u hu
  obtain ⟨_,right,smoothU,height⟩ := graph u hu
  have base : coordinateToEuclidean (Z 0)=X p := by dsimp [Z,X]; rw [start]
  change (normalReferencePlane (euclideanUnitChartNormal Z 0)).orthogonalProjectionOnto
    (coordinateToEuclidean (Z (s u))-coordinateToEuclidean (Z 0))=u at right
  change |⟪_,coordinateToEuclidean (Z (s u))-coordinateToEuclidean (Z 0)⟫|≤_ at height
  rw [base] at right height
  exact ⟨right,smoothU,height⟩
end
end TwoAxisHelicoid.Paper
