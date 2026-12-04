import TwoAxisHelicoid.PaperUniformTiltedGraphBounds
import TwoAxisHelicoid.UniformFirstDerivativeCompactness
import TwoAxisHelicoid.UniformTangentGraphCompactness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix
open scoped Topology ContDiff RealInnerProductSpace

/-- The Cartesian coordinate norm gives simultaneous uniform bounds for
all Euclidean orthogonal transformations and their inverses. -/
theorem uniform_cartesian_orthogonal_bounds :
    ∃ K:ℝ,0<K ∧ ∀ T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ),
      (∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y) → ‖T.toContinuousLinearMap‖≤K ∧ ‖T.symm.toContinuousLinearMap‖≤K := by
  let k := ‖surfaceCartesianEquiv.toContinuousLinearMap‖*‖coordinateToEuclidean‖
  have kp : 0≤k := by dsimp [k]; positivity
  have all (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (orth:∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y) : ‖T.toContinuousLinearMap‖≤k := by
    apply ContinuousLinearMap.opNorm_le_bound _ kp
    intro x
    have iso : ‖coordinateToEuclidean (T x)‖=‖coordinateToEuclidean x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [←real_inner_self_eq_norm_sq,coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,
        star_trivial,orth]
    calc
      _ ≤ ‖surfaceCartesianEquiv.toContinuousLinearMap‖*‖coordinateToEuclidean (T x)‖ :=
        surfaceCartesianEquiv.toContinuousLinearMap.le_opNorm (coordinateToEuclidean (T x))
      _ ≤ k*‖x‖ := by
        rw [iso,show k= _ from rfl,mul_assoc]
        exact mul_le_mul_of_nonneg_left (coordinateToEuclidean.le_opNorm x) (norm_nonneg _)
  refine ⟨1+k,by linarith,?_⟩
  intro T orth
  have inv (x y : Fin 3→ℝ) : T.symm x ⬝ᵥ T.symm y=x ⬝ᵥ y := by
    simpa only [T.apply_symm_apply] using (orth (T.symm x) (T.symm y)).symm
  exact ⟨(all T orth).trans (by linarith),(all T.symm inv).trans (by linarith)⟩

/-- Compactness of the spatial parametrizations in their moving physical
frames, including injectivity of the derivative of their actual limit. -/
theorem tilted_filled_graphs_spatial_c1_subsequence
    {r : ℝ} (rp : 0<r) (T : ℕ→(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (u:ℕ→ℂ→ℝ)
    (orth : ∀ n x y,T n x ⬝ᵥ T n y=x ⬝ᵥ y) (zero : ∀ n,u n 0=0)
    (sm : ∀ n z,z∈ball (0:ℂ) r → ContDiffAt ℝ ∞ (u n) z ∧ MinimalGraphEquation (u n) z)
    (slope : ∀ n z,z∈ball (0:ℂ) r → ‖fderiv ℝ (u n) z‖≤1/100) :
    ∃ (σ:ℕ→ℕ) (f:ℂ→Fin 3→ℝ) (D:ℂ→ℂ→L[ℝ](Fin 3→ℝ)),StrictMono σ ∧ f 0=0 ∧
      ContinuousOn f (closedBall 0 (r/8)) ∧ ContinuousOn D (closedBall 0 (r/8)) ∧
      TendstoUniformlyOn (fun n=>(T (σ n)) ∘ euclideanGraph (u (σ n))) f atTop (closedBall 0 (r/8)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (T (σ n) ∘ euclideanGraph (u (σ n)))) D atTop (closedBall 0 (r/8)) ∧
      ∀ z∈ball (0:ℂ) (r/8),HasFDerivAt f (D z) z ∧ ContDiffAt ℝ 1 f z ∧ Function.Injective (D z) := by
  obtain ⟨K,Kp,all⟩ := uniform_cartesian_orthogonal_bounds
  let F n := T n ∘ euclideanGraph (u n)
  have data n := tilted_filled_graph_derivative_bounds rp (T n) (all _ (orth n)).1 (all _ (orth n)).2 (sm n) (slope n)
  have centers n : F n 0=0 := by
    simp [F,euclideanGraph,zero]
  have df n z (hz:z∈ball (0:ℂ) (r/4)) := ((data n).1 z hz).1
  have du n z (hz:z∈ball (0:ℂ) (r/4)) := ((data n).1 z hz).2.1
  obtain ⟨σ,f,D,seq,cf,cd,uf,ud,der,f0⟩ := uniform_first_derivative_subsequence F
    (show 0<r/4 by linarith) Kp.le (show 0≤K*(172032/r) by positivity)
    centers df du (fun n z w hz hw => (convex_ball (0:ℂ) (r/4)).norm_image_sub_le_of_norm_fderiv_le
      (df n) (du n) hz hw) (fun n z w hz hw => (data n).2 z hz w hw)
  have rr : r/4/2=r/8 := by ring
  rw [rr] at cf cd uf ud der
  refine ⟨σ,f,D,seq,f0,cf,cd,uf,ud,?_⟩
  intro z hz
  refine ⟨der z hz,contDiffAt_one_iff.mpr ⟨D,ball (0:ℂ) (r/8),isOpen_ball.mem_nhds hz,
    cd.mono ball_subset_closedBall,der⟩,?_⟩
  have inner := ball_subset_ball (x:=(0:ℂ)) (show r/8≤r/4 by linarith) hz
  have lower (v:ℂ) : ‖v‖≤(2*K)*‖D z v‖ := by
    have eval : Continuous (fun B : ℂ→L[ℝ](Fin 3→ℝ) => B v) := continuous_id.clm_apply continuous_const
    have lim := ((eval.tendsto (D z)).comp (ud.tendsto_at (ball_subset_closedBall hz))).norm
    exact ge_of_tendsto (lim.const_mul (2*K)) (Eventually.of_forall fun n=>((data (σ n)).1 z inner).2.2 v)
  intro b c eq
  have h := lower (b-c)
  rw [map_sub,eq,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_cartesian_orthogonal_bounds
#print axioms TwoAxisHelicoid.Paper.tilted_filled_graphs_spatial_c1_subsequence
