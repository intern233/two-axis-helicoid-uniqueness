import TwoAxisHelicoid.PaperDilationGraphCompactness
import TwoAxisHelicoid.UniformMinimalConformalEmbedding
import TwoAxisHelicoid.BoundedMinimalDiskLimit

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Actual centered dilations with curvature at most two on the unit
ball have uniformly sized conformal patches and an analytic immersed
minimal limit. Every approximating map is in the original raw surface;
there is no assumed minimal-surface compactness theorem. -/
theorem paper_normalized_bounded_dilations_minimal_limit (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (p : ℕ → s.carrier)
    (bounded : ∀ n, ∀ q : s.carrier,
      ‖coordinateToEuclidean (centeredCurvatureDilation s.position (p n) (a n) q)‖≤1 →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (p n) (a n)) q≤2) :
    ∃ (φ : ℕ → ℂ → s.carrier) (G : ℕ → ℂ → ℂ)
      (l : Ultrafilter ℕ) (g : ℂ → ℂ) (X : ℂ → Fin 3 → ℝ),
      let Z := fun n => centeredCurvatureDilation s.position (p n) (a n)
      (l : Filter ℕ)≤atTop ∧
      (∀ n, φ n 0=p n ∧ InjOn (φ n) (ball 0 (1/4096)) ∧
        AnalyticOnNhd ℂ (G n) (ball 0 (1/4096)) ∧
        ∀ z∈ball 0 (1/4096), ‖G n z‖≤6 ∧
          HasFDerivAt (Z n ∘ φ n) (nullRealDerivative (finiteGaussTriple (G n z) 1)) z) ∧
      X 0=0 ∧ AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧
      AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
      (∀ z∈ball 0 (1/4096), HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧
        Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0) ∧
      TendstoLocallyUniformlyOn (fun n => Z n ∘ φ n) X (l : Filter ℕ) (ball 0 (1/4096)) ∧
      TendstoLocallyUniformlyOn
        (fun n z => nullRealDerivative (finiteGaussTriple (G n z) 1))
        (fun z => nullRealDerivative (finiteGaussTriple (g z) 1)) (l : Filter ℕ) (ball 0 (1/4096)) := by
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
  have disks (n : ℕ) : ∃ (φ : ℂ → s.carrier) (G : ℂ → ℂ),
      φ 0=p n ∧ InjOn φ (ball 0 (1/4096)) ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      ∀ z∈ball 0 (1/4096), ‖G z‖≤6 ∧
        HasFDerivAt (Z n ∘ φ) (nullRealDerivative (finiteGaussTriple (G z) 1)) z := by
    obtain ⟨patch⟩ := minimal_curvature_ball_uniform_tangent_graph (embedded n) (regular n) (minimal n)
      continuous unit (normal n) (p n) (B:=2) (r:=1/32) (R:=1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        intro q hq
        apply bounded n q
        simpa only [center,map_zero,dist_zero_right] using hq)
    have curvature (z : ℂ) (hz : z∈ball 0 (1/32)) :
        surfaceCurvatureScale (Z n) (patch.complexParameter (unit (p n)) z)≤2 := by
      apply bounded n
      have travel := patch.travel (normalReferencePlaneCoordinates (unit (p n)) z)
        ((normalReferencePlaneCoordinates_ball (unit (p n))).mpr hz)
      rw [center,map_zero,dist_zero_right,LinearIsometryEquiv.norm_map] at travel
      have small := mem_ball_zero_iff.mp hz
      change ‖coordinateToEuclidean (Z n (patch.complexParameter (unit (p n)) z))‖≤_ at travel
      linarith
    obtain ⟨φ,G,at0,injective,analytic,data⟩ := uniform_tangent_graph_actual_conformal_embedding
      patch (embedded n).isEmbedding (regular n) (minimal n) continuous unit (normal n) curvature
    exact ⟨φ,G,at0,injective,analytic,fun z hz => ⟨(data z hz).1,(data z hz).2.2⟩⟩
  choose φ G at0 injective analytic data using disks
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨g,X,ag,_,_,_,xzero,ax,hx,dx,cx,cdx⟩ := bounded_gauss_minimal_disk_limit l
    (fun n => Z n ∘ φ n) G (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<6)
    (fun n => by change Z n (φ n 0)=0; rw [at0,center]) analytic
    (fun n z hz => (data n z hz).1) (fun n z hz => (data n z hz).2)
  exact ⟨φ,G,l,g,X,Ultrafilter.of_le atTop,
    fun n => ⟨at0 n,injective n,analytic n,data n⟩,xzero,ag,ax,hx,dx,cx,cdx⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_normalized_bounded_dilations_minimal_limit
