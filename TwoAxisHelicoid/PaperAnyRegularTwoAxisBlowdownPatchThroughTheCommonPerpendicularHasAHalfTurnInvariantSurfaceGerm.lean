import TwoAxisHelicoid.PaperEveryActualSampleApproachingANonzeroThirdAxisPointAtBlowdownHasZeroNormalComponentAlongThatAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- A real orthogonal symmetry of the original material takes every
genuine regular blowdown patch to another genuine patch, with the same
filter and scales. Its marked spatial position is specified exactly. -/
theorem an_orthogonal_symmetry_of_the_original_material_transports_its_entire_regular_blowdown_patch
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}
    (P:ActualRegularLimitPatch s a l L x)(F:s.carrier→s.carrier)
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(dot:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)
    (act:∀q,s.position (F q)=T (s.position q)):
    ∃Q:ActualRegularLimitPatch s a l univ (coordinateToEuclidean (T (P.position 0))),
      Q.position=T ∘ P.position ∧ Q.parameter=fun i z=>F (P.parameter i z):=by
  let Y:=fun i z=>a i • s.position (P.parameter i z)
  let B:=fun i z=>a i • s.position (F (P.parameter i z))
  let D:=T.toContinuousLinearMap
  let W:=(ContinuousLinearMap.compL ℝ ℂ (Fin 3→ℝ) (Fin 3→ℝ)) D
  have eq(i:ℕ):B i=D ∘ Y i:=funext (fun z=>by simp only [B,Y,D,Function.comp_apply,act,map_smul];rfl)
  have dX(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):DifferentiableAt ℝ P.position z:=(P.analytic z hz).differentiableAt
  have derivative(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):fderiv ℝ (D ∘ P.position) z=W (fderiv ℝ P.position z):=
    (D.hasFDerivAt.comp z (dX z hz).hasFDerivAt).fderiv
  have derivativeB(i:ℕ)(z:ℂ)(hz:z∈ball (0:ℂ) (1/4096)):fderiv ℝ (B i) z=W (fderiv ℝ (Y i) z):=by
    rw [eq]
    exact (D.hasFDerivAt.comp z (P.differentiable i z hz).hasFDerivAt).fderiv
  refine ⟨⟨fun i z=>F (P.parameter i z),D ∘ P.position,rfl,fun z hz=>(D.analyticAt (P.position z)).comp (P.analytic z hz),
    fun z hz=>(P.harmonic z hz).comp_CLM D,?_,?_,fun _ _=>mem_univ _,?_,?_,?_⟩,rfl,rfl⟩
  · intro z hz
    apply (conformalCoordinateDerivatives_iff_dot (D.differentiableAt.comp z (dX z hz))).mpr
    have h:=(conformalCoordinateDerivatives_iff_dot (dX z hz)).mp (P.conformal z hz)
    rw [derivative z hz]
    change T _ ⬝ᵥ T _=T _ ⬝ᵥ T _ ∧ T _ ⬝ᵥ T _=0
    simpa only [dot] using! h
  · intro z hz
    rw [derivative z hz]
    exact T.injective.comp (P.regular z hz)
  · intro i z hz
    change DifferentiableAt ℝ (B i) z
    rw [eq]
    exact D.differentiableAt.comp z (P.differentiable i z hz)
  · apply (D.uniformContinuous.comp_tendstoLocallyUniformlyOn P.values).congr_inseparable
    exact Eventually.of_forall fun i z _=>Inseparable.of_eq (congrFun (eq i).symm z)
  · apply ((W.uniformContinuous.comp_tendstoLocallyUniformlyOn P.derivatives).congr_inseparable ?_).congr_right
      (fun z hz=>(derivative z hz).symm)
    exact Eventually.of_forall fun i z hz=>Inseparable.of_eq (derivativeB i z hz).symm

/-- At every point fixed by the third-axis half-turn, the actual
regular patch and its spatial half-turn have the same embedded surface
germ, not just the same tangent plane. -/
theorem every_actual_regular_patch_centered_on_the_common_perpendicular_is_invariant_as_a_germ
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(ap:∀i,0<a i){l:Ultrafilter ℕ}{L:Set E3}{t:ℝ}
    (P:ActualRegularLimitPatch s a l L (coordinateToEuclidean ![0,t,0])) :
    ∀W∈𝓝 (0:ℂ),∀ᶠ z in 𝓝 (0:ℂ),halfTurnY (P.position z)∈P.position '' W:=by
  obtain ⟨f,g,_,_,fx,gz,_,_,_⟩:=paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  have dot(u v:Fin 3→ℝ):halfTurnY_linEquiv u ⬝ᵥ halfTurnY_linEquiv v=u ⬝ᵥ v:=by
    simp [halfTurnY_linEquiv,halfTurnY,dotProduct,Fin.sum_univ_three]
  obtain ⟨Q,eq,_⟩:=an_orthogonal_symmetry_of_the_original_material_transports_its_entire_regular_blowdown_patch
    P (f ∘ g) halfTurnY_linEquiv dot (fun q=>by
      rw [Function.comp_apply,fx,gz];ext j;fin_cases j <;> simp [halfTurnX,halfTurnZ,halfTurnY_linEquiv,halfTurnY])
  let U:ActualRegularLimitPatch s a l univ (coordinateToEuclidean ![0,t,0]):=
    ⟨P.parameter,P.position,P.center,P.analytic,P.harmonic,P.conformal,P.regular,fun _ _=>mem_univ _,P.differentiable,P.values,P.derivatives⟩
  have center:P.position 0=![0,t,0]:=surfaceCartesianEquiv.symm.injective P.center
  have same:U.position 0=Q.position 0:=by rw [eq];change P.position 0=halfTurnY (P.position 0);rw [center];ext j;fin_cases j <;> simp [halfTurnY]
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  intro W hw
  obtain ⟨V,B,_,bo,_,bz,vs,_,_,_,images⟩:=U.compatible ap Q z0 z0 same hw (univ_mem:univ∈𝓝 (0:ℂ))
  filter_upwards [bo.mem_nhds bz] with z zin
  apply Set.image_mono vs
  change halfTurnY (P.position z)∈U.position '' V
  rw [images]
  exact ⟨z,zin,congrFun eq z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_orthogonal_symmetry_of_the_original_material_transports_its_entire_regular_blowdown_patch
#print axioms TwoAxisHelicoid.Paper.every_actual_regular_patch_centered_on_the_common_perpendicular_is_invariant_as_a_germ
