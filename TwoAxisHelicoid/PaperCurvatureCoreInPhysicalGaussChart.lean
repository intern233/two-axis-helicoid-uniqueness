import TwoAxisHelicoid.PaperNormalizedGaussCurvatureRatio
import TwoAxisHelicoid.PaperGaussJetQuantitativeNoncollapse

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology ContDiff Manifold

/-- A nonzero normalized center curvature supplies a uniform core on which the
actual curvature remains a definite fraction of the spatial dilation. -/
theorem bounded_gauss_coordinate_has_physical_curvature_core {e:ℝ} (ep:0<e) :
    ∃ r c:ℝ,0<r ∧ r<1/4096 ∧ 0<c ∧
    ∀ {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] (Y:M→Fin 3→ℝ),
      (∀ q,RegularImmersionChart Y (chartAt ℂ q)) →
      (∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0) →
      ∀ (a:ℝ),0<a → ∀ (y:Fin 3→ℝ) (F:ℂ→M) (G:ℂ→ℂ),
      ContinuousOn F (ball 0 (1/4096)) → AnalyticOnNhd ℂ G (ball 0 (1/4096)) →
      (∀ z∈ball (0:ℂ) (1/4096),‖G z‖≤6 ∧ HasFDerivAt (fun w=>a • (Y (F w)-y))
        (nullRealDerivative (finiteGaussTriple (G z) 1)) z) →
      e≤ surfaceCurvatureScale Y (F 0)/a → ∀ z∈ball (0:ℂ) r,c*a≤ surfaceCurvatureScale Y (F z) := by
  let R:ℝ:=1/4096
  let r:=min (R/4) ((e/4)*R^2/(32*6))
  have Rp:0<R:=by norm_num [R]
  have rp:0<r:=lt_min (by positivity) (by positivity)
  have rR:r<R:=(min_le_left _ _).trans_lt (by linarith)
  let c:=e/(2*37^2)
  refine ⟨r,c,rp,rR,by positivity,?_⟩
  intro M _ _ Y reg mn a ap y F G cf an bd h z hz
  have eqn(w:ℂ)(hw:w∈ball 0 R):=normalized_gauss_chart_physical_curvature reg mn ap y isOpen_ball cf an (fun v hv=>(bd v hv).2) hw
  have z0:(0:ℂ)∈ball 0 R:=mem_ball_self Rp
  have low0:e/4≤‖deriv G 0‖:=by
    have one:(1:ℝ)≤(1+normSq (G 0))^2:=one_le_pow₀ (by linarith [normSq_nonneg (G 0)])
    have key:=mul_le_mul h one zero_le_one (ep.le.trans h)
    nlinarith [eqn 0 z0]
  have near:=bounded_holomorphic_derivative_preserves_half_lower_bound (r:=R) (B:=6)
    (d:=e/4) (by positivity) Rp (by norm_num) an (fun v hv=>(bd v hv).1) low0 (mem_ball_zero_iff.mp hz)
  have inside:z∈ball 0 R:=ball_subset_ball rR.le hz
  have bound:normSq (G z)≤36:=by
    rw [normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (bd z inside).1 2).trans (by norm_num)
  have sq:(1+normSq (G z))^2≤(37:ℝ)^2:=pow_le_pow_left₀ (by linarith [normSq_nonneg (G z)]) (by linarith) 2
  have kk:0≤ surfaceCurvatureScale Y (F z)/a:=div_nonneg (surfaceCurvatureScale_nonnegative _ _) ap.le
  have hi:=mul_le_mul_of_nonneg_left sq kk
  have out:c≤ surfaceCurvatureScale Y (F z)/a:=by dsimp [c];nlinarith only [eqn z inside,hi,near]
  exact (le_div_iff₀ ap).mp out

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_gauss_coordinate_has_physical_curvature_core
