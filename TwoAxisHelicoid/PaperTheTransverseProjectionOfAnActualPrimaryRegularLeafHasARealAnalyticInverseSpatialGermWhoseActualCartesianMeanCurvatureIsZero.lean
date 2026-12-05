import TwoAxisHelicoid.PaperTransverseLeafProjection
import TwoAxisHelicoid.PaperEveryTrueHeightIsRealAnalyticInTransversePhysicalProjectionCoordinates
import TwoAxisHelicoid.PaperSmoothLimitMeanCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- The local inverse parametrizes the actual leaf and retains the mean
curvature equation from its harmonic conformal atlas patch. -/
theorem BlowdownRegularAtlas.at_every_transverse_point_of_an_actual_regular_leaf_the_projection_has_a_real_analytic_inverse_spatial_germ_with_zero_cartesian_mean_curvature
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x:E3}(regular:x∈L\S)(q:IntrinsicBlowdownLeaf A x)(P:E3→L[ℝ]ℂ)
    (kernel:∀v∈A.tangentPlane q.position,P (coordinateToEuclidean v)=0 → v=0):
    letI:=A.intrinsicLeafTopology regular
    ∃g:ℂ→E3,AnalyticAt ℝ g (P q.position) ∧
      coordinateMeanCurvature (surfaceCartesianEquiv ∘ g) (P q.position)=0 ∧
      (∀v:ℂ,surfaceCartesianEquiv (fderiv ℝ g (P q.position) v)∈A.tangentPlane q.position) ∧
      (∀ᶠ z in 𝓝 (P q.position),P (g z)=z) ∧ (∀ᶠ v:IntrinsicBlowdownLeaf A x in 𝓝 q,v.position=g (P v.position)) := by
  let _:=A.intrinsicLeafTopology regular
  have reg:=A.leaf_subset_regular regular q.mem_leaf
  let Q:=A.patches q.position reg
  obtain ⟨e,r,rp,_,qs,zero,target,compatible⟩:=A.intrinsicLeaf_chart_at regular q
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  have base:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have dQ:HasFDerivAt Q.position (fderiv ℝ Q.position 0) 0:=(Q.analytic 0 base).differentiableAt.hasFDerivAt
  let T:=P.comp (coordinateToEuclidean.comp (fderiv ℝ Q.position 0))
  have der:HasFDerivAt F T 0:=P.hasFDerivAt.comp 0 (coordinateToEuclidean.hasFDerivAt.comp 0 dQ)
  have inj:Injective T:=by
    intro p₁ p₂ equal
    let u:=p₁-p₂
    have eq:T u=0:=by simp [u,map_sub,equal]
    apply sub_eq_zero.mp
    have member:fderiv ℝ Q.position 0 u∈A.tangentPlane q.position:=by
      rw [←A.tangentPlane_eq_of_patch reg Q base Q.center]
      exact ⟨u,rfl⟩
    apply Q.regular 0 base
    rw [map_zero]
    exact kernel _ member eq
  let D:ℂ≃L[ℝ]ℂ:= (LinearEquiv.ofBijective T.toLinearMap
    ⟨inj,LinearMap.surjective_of_injective (f:=T.toLinearMap) inj⟩).toContinuousLinearEquiv
  have ay:AnalyticAt ℝ Y 0:=(coordinateToEuclidean.analyticAt _).comp (Q.analytic 0 base)
  have sm:ContDiffAt ℝ ω F 0:=((P.analyticAt _).comp ay).contDiffAt
  have df:HasFDerivAt F (D:ℂ→L[ℝ]ℂ) 0:=der
  let d:=sm.toOpenPartialHomeomorph F df (by simp)
  have ds:0∈d.source:=sm.mem_toOpenPartialHomeomorph_source df (by simp)
  have center:d 0=P q.position:=congrArg P Q.center
  have back:d.symm (P q.position)=0:=center ▸ d.left_inv ds
  have inv:ContDiffAt ℝ ω d.symm (P q.position):=center ▸ sm.to_localInverse df (by simp)
  let g:=Y ∘ d.symm
  have ag:AnalyticAt ℝ g (P q.position):=(back.symm ▸ ay).comp inv.analyticAt
  have atZero:coordinateMeanCurvature Q.position 0=0:=by
    obtain ⟨len,ortho⟩:=(conformalCoordinateDerivatives_iff_dot (Q.analytic 0 base).differentiableAt).mp (Q.conformal 0 base)
    exact conformal_harmonic_coordinate_mean_curvature_zero (Q.harmonic 0 base) rfl len.symm ortho
  have physical:surfaceCartesianEquiv ∘ g=Q.position ∘ d.symm:=by
    funext z
    exact surfaceCartesian_toEuclidean _
  refine ⟨g,ag,?_,?_,?_,?_⟩
  · rw [physical]
    have sQ:ContDiffAt ℝ 2 Q.position 0:=(Q.analytic 0 base).contDiffAt
    exact minimal_surface_reparametrization (back.symm ▸ sQ) (inv.of_le (by simp)) (back.symm ▸ atZero)
  · intro u
    let z:=P q.position
    have dG:=surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z ag.differentiableAt.hasFDerivAt
    have dY:HasFDerivAt Q.position (fderiv ℝ Q.position 0) (d.symm z):=back.symm ▸ dQ
    have dF:=dY.comp z (inv.differentiableAt (by simp)).hasFDerivAt
    have same:(surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ g z))=(fderiv ℝ Q.position 0).comp (fderiv ℝ d.symm z):=by
      change HasFDerivAt (surfaceCartesianEquiv ∘ g) _ z at dG
      rw [physical] at dG
      exact dG.unique dF
    rw [←A.tangentPlane_eq_of_patch reg Q base Q.center]
    exact ⟨fderiv ℝ d.symm z u,(congrArg (fun f:ℂ→L[ℝ](Fin 3→ℝ)=>f u) same).symm⟩
  · have target':P q.position∈d.target:=center ▸ d.map_source ds
    filter_upwards [d.open_target.mem_nhds target'] with z hz
    exact d.right_inv hz
  · have near:∀ᶠ v in 𝓝 q,e v∈d.source:=e.continuousAt qs (d.open_source.mem_nhds (zero ▸ ds))
    filter_upwards [near,e.open_source.mem_nhds qs] with v vd ve
    have chart:e v∈ball 0 r:=target ▸ e.map_source ve
    have pos:v.position=Y (e v):=by change v.position=coordinateToEuclidean (Q.position (e v));rw [←compatible _ chart,e.left_inv ve]
    have eq:d (e v)=P v.position:=congrArg P pos.symm
    change v.position=Y (d.symm (P v.position))
    rw [←eq,d.left_inv vd,pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.at_every_transverse_point_of_an_actual_regular_leaf_the_projection_has_a_real_analytic_inverse_spatial_germ_with_zero_cartesian_mean_curvature
