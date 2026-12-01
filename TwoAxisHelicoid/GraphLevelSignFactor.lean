import TwoAxisHelicoid.LocalSmoothHyperplaneFactor
import TwoAxisHelicoid.RegularGraphCoordinates

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology ContDiff

/-- Cartesian coordinates given by height above a fixed graph. -/
def graphCartesianPoint (g : ℂ → ℝ) (p : ℝ × ℂ) : Fin 3 → ℝ :=
  ![p.2.re,p.2.im,g p.2+p.1]

theorem graphCartesianPoint_analytic {g : ℂ → ℝ} {b : ℂ} {r : ℝ}
    (analytic : AnalyticAt ℝ g b) : AnalyticAt ℝ (graphCartesianPoint g) (r,b) := by
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.analyticAt _ |>.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)
  · exact Complex.imCLM.analyticAt _ |>.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)
  · exact (analytic.comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt _)).add
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).analyticAt _)

theorem graphCartesianPoint_reconstruct (g : ℂ → ℝ) (P : Fin 3 → ℝ) :
    graphCartesianPoint g (P 2-g (spatialGraphProjection 0 1 P),
      spatialGraphProjection 0 1 P)=P := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · change g (spatialGraphProjection 0 1 P)+(P 2-g (spatialGraphProjection 0 1 P))=P 2
    ring

private theorem graphCartesianPoint_first_derivative (g : ℂ → ℝ) (b : ℂ) :
    HasDerivAt (fun r : ℝ => graphCartesianPoint g (r,b)) (![0,0,1]) 0 := by
  have equal : (fun r : ℝ => graphCartesianPoint g (r,b))=
      (fun r : ℝ => graphCartesianPoint g (0,b)+r • (![0,0,1] : Fin 3 → ℝ)) := by
    funext r j
    fin_cases j <;> simp [graphCartesianPoint]
  rw [equal]
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id (0:ℝ)).smul_const (![0,0,1] : Fin 3 → ℝ)).const_add
      (graphCartesianPoint g (0,b))

/-- A regular ambient level defining the same graph differs from
height above that graph by a continuous factor which is nonzero at the
base point. The factor and its fixed sign are proved, rather than
assumed as an identification of the two sides of the surface. -/
theorem graph_level_nonzero_factor {g : ℂ → ℝ} {L : (Fin 3 → ℝ) → ℝ}
    {P : Fin 3 → ℝ} {a : ℝ}
    (analyticG : AnalyticAt ℝ g (spatialGraphProjection 0 1 P))
    (analyticL : AnalyticAt ℝ L P)
    (onGraph : g (spatialGraphProjection 0 1 P)=P 2)
    (zeroGraph : ∀ᶠ w in 𝓝 (spatialGraphProjection 0 1 P),
      L (graphCartesianPoint g (0,w))=a)
    (transverse : fderiv ℝ L P (![0,0,1])≠0) :
    ∃ K : (Fin 3 → ℝ) → ℝ, ContinuousAt K P ∧ K P≠0 ∧
      (∀ᶠ Q in 𝓝 P, L Q-a=(Q 2-g (spatialGraphProjection 0 1 Q))*K Q) ∧
      (∀ᶠ Q in 𝓝 P, 0<K P*K Q) := by
  let b := spatialGraphProjection 0 1 P
  let F := fun p : ℝ × ℂ => L (graphCartesianPoint g p)-a
  have center : graphCartesianPoint g (0,b)=P := by
    have equal := graphCartesianPoint_reconstruct g P
    rw [onGraph,sub_self] at equal
    exact equal
  have baseAnalytic : AnalyticAt ℝ L (graphCartesianPoint g (0,b)) := by
    rw [center]
    exact analyticL
  have analytic : AnalyticAt ℝ F (0,b) :=
    (baseAnalytic.comp (graphCartesianPoint_analytic analyticG)).sub analyticAt_const
  have coordinateDerivative : HasDerivAt (fun r : ℝ => F (r,b))
      (fderiv ℝ F (0,b) (1,0)) 0 := by
    have pair : HasDerivAt (fun r : ℝ => (r,b)) (1,0) 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 b)
    simpa only [Function.comp_def] using
      analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 pair
  have ambientDerivative : HasDerivAt (fun r : ℝ => F (r,b))
      (fderiv ℝ L P (![0,0,1])) 0 := by
    have base : HasFDerivAt L (fderiv ℝ L P) (graphCartesianPoint g (0,b)) :=
      center.symm ▸ analyticL.differentiableAt.hasFDerivAt
    exact (base.comp_hasDerivAt 0 (graphCartesianPoint_first_derivative g b)).sub_const a
  have nonzero : fderiv ℝ F (0,b) (1,0)≠0 := by
    rw [coordinateDerivative.unique ambientDerivative]
    exact transverse
  have zero : ∀ᶠ w in 𝓝 b, F (0,w)=0 :=
    zeroGraph.mono (fun _ equal => sub_eq_zero.mpr equal)
  obtain ⟨H,smooth,h0,factor,sign⟩ :=
    analytic_germ_hyperplane_nonzero_factor analytic zero nonzero
  let coords := fun Q : Fin 3 → ℝ =>
    (Q 2-g (spatialGraphProjection 0 1 Q),spatialGraphProjection 0 1 Q)
  have coordCenter : coords P=(0,b) := by
    simp only [coords,onGraph,sub_self,b]
  have continuousCoords : ContinuousAt coords P :=
    (((continuous_apply 2).continuousAt.sub
      (analyticG.continuousAt.comp (spatialGraphProjection 0 1).continuous.continuousAt)).prodMk
      (spatialGraphProjection 0 1).continuous.continuousAt)
  have tends : Tendsto coords (𝓝 P) (𝓝 (0,b)) :=
    coordCenter ▸ continuousCoords.tendsto
  let K := H ∘ coords
  have value : K P=H (0,b) := congrArg H coordCenter
  refine ⟨K,smooth.continuous.continuousAt.comp continuousCoords,?_,?_,?_⟩
  · rw [value]
    exact h0
  · filter_upwards [tends.eventually factor] with Q equal
    change L (graphCartesianPoint g (coords Q))-a=(coords Q).1*H (coords Q) at equal
    rw [graphCartesianPoint_reconstruct] at equal
    exact equal
  · filter_upwards [tends.eventually sign] with Q positive
    simpa only [value,K,Function.comp_apply] using positive

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.graph_level_nonzero_factor
