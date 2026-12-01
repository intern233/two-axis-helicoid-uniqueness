import TwoAxisHelicoid.PaperCenteredEndDisks
import TwoAxisHelicoid.PuncturedMinimalUnitNormal
import TwoAxisHelicoid.OriginalCurvatureBlowup
import TwoAxisHelicoid.SurfacePositiveDilation
import TwoAxisHelicoid.UniformTangentGraphCompactness
import TwoAxisHelicoid.UniformTangentGraphMinimal

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Uniform local curvature bounds on actual centered dilations of a
raw paper surface produce actual embedded smooth minimal patches and
a nondegenerate C¹ subsequential limit. This is the regular-region
compactness step; neither helicoidal asymptotics nor a limiting plane
is a hypothesis. -/
theorem paper_bounded_dilations_c1_patches (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (p : ℕ → s.carrier)
    {R B r : ℝ} (Bp : 0≤B) (rp : 0<r) (room : 4*r≤R) (angle : 4*B*r≤1/4)
    (bounded : ∀ n, ∀ q : s.carrier,
      ‖coordinateToEuclidean (centeredCurvatureDilation s.position (p n) (a n) q)‖≤R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (p n) (a n)) q≤B) :
    ∃ (φ : ℕ → ℂ → s.carrier) (σ : ℕ → ℕ)
      (f : ℂ → E3) (D : ℂ → ℂ →L[ℝ] E3),
      let Z := fun n => centeredCurvatureDilation s.position (p n) (a n)
      let F := fun n => (coordinateToEuclidean ∘ Z n) ∘ φ n
      (∀ n, φ n 0=p n ∧ InjOn (φ n) (ball 0 r) ∧
        ∀ z∈ball 0 r, ContDiffAt ℝ ∞ (Z n ∘ φ n) z ∧
          Injective (fderiv ℝ (Z n ∘ φ n) z) ∧ coordinateMeanCurvature (Z n ∘ φ n) z=0) ∧
      StrictMono σ ∧ f 0=0 ∧
      ContinuousOn f (closedBall 0 (r/2)) ∧ ContinuousOn D (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => F (σ n)) f atTop (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (σ n))) D atTop (closedBall 0 (r/2)) ∧
      ∀ z∈ball 0 (r/2), ContDiffAt ℝ 1 f z ∧ HasFDerivAt f (D z) z ∧
        Injective (D z) ∧ ∀ v, ‖v‖≤‖D z v‖ ∧ ‖D z v‖≤2*‖v‖ := by
  classical
  let Z := fun n => centeredCurvatureDilation s.position (p n) (a n)
  obtain ⟨N,continuous,unit,perpendicular⟩ := punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  have embedded (n : ℕ) : IsClosedEmbedding (Z n) :=
    centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p n) (positive n)
  have regular (n : ℕ) (q : s.carrier) : RegularImmersionChart (Z n) (chartAt ℂ q) :=
    regular_chart_positive_dilation (s.regular_charts q) (positive n) (s.position (p n))
  have minimal (n : ℕ) (q : s.carrier) :
      coordinateMeanCurvature (Z n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 :=
    coordinate_minimal_dilation_translation (positive n).ne' (s.position (p n)) (s.minimal q)
  have normal (n : ℕ) (q : s.carrier) (v : ℂ) :
      ⟪coordinateToEuclidean (fderiv ℝ (Z n ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0 :=
    positive_surface_dilation_normal s.regular_charts perpendicular (a n) (s.position (p n)) q v
  have center (n : ℕ) : Z n (p n)=0 := centeredCurvatureDilation_center _ _ _
  have patches (n : ℕ) : Nonempty (UniformTangentGraph (Z n) N (p n) B r) := by
    apply minimal_curvature_ball_uniform_tangent_graph (embedded n) (regular n) (minimal n)
      continuous unit (normal n) (p n) Bp rp room angle
    intro q hq
    apply bounded n q
    simpa only [center,map_zero,dist_zero_right] using hq
  let g : ∀ n, UniformTangentGraph (Z n) N (p n) B r := fun n => Classical.choice (patches n)
  let φ := fun n => (g n).complexParameter (unit (p n))
  obtain ⟨σ,f,D,increasing,zero,cf,cd,fc,dc,limit⟩ :=
    uniform_tangent_graph_c1_subsequence Bp rp g (fun n => unit (p n)) center
  refine ⟨φ,σ,f,D,?_,increasing,zero,cf,cd,fc,dc,limit⟩
  intro n
  refine ⟨(g n).complexParameter_zero (unit (p n)),?_,?_⟩
  · intro z hz w hw equal
    apply (normalReferencePlaneCoordinates (unit (p n))).injective
    apply (g n).injective ((normalReferencePlaneCoordinates_ball (unit (p n))).mpr hz)
      ((normalReferencePlaneCoordinates_ball (unit (p n))).mpr hw)
    exact equal
  · intro z hz
    exact ⟨(g n).complexCartesian_smooth (unit (p n)) hz,
      (g n).complexCartesian_immersion (unit (p n)) hz,
      (g n).complexCartesian_minimal (unit (p n)) (embedded n).isEmbedding (regular n) (minimal n) hz⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_bounded_dilations_c1_patches
