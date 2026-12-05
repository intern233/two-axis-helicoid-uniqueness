import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The actual companion is only differentiated on the end. Its true axial
component admits a global representative bounded on each ambient ball and
equal to that same component at every sufficiently distant material point. -/
theorem the_true_axial_companion_admits_a_global_cutoff_bounded_on_each_ambient_ball
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→DifferentiableAt ℝ (Y ∘ p) u)
    (m:E3):
    ∃F:s.carrier→ℝ,(∀C:ℝ,∃B:ℝ,∀q,‖coordinateToEuclidean (s.position q)‖≤C→|F q|≤B) ∧
      ∃D:ℝ,0<D ∧ ∀q,D≤‖coordinateToEuclidean (s.position q)‖→F q=inner ℝ m (coordinateToEuclidean (Y q)):=by
  classical
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨b,inc⟩:=(core.image emb.continuous).isBounded.subset_closedBall (0:E3)
  let D:=max 0 b+1
  have dp:0<D:=by dsimp [D]; linarith only [le_max_left (0:ℝ) b]
  let f:=fun q=>inner ℝ m (coordinateToEuclidean (Y q))
  let F:=fun q=>if D≤‖X q‖ then f q else 0
  have fc(q:s.carrier)(hr:D≤‖X q‖):ContinuousAt f q:=by
    have qk:q∉K:=by
      intro hk
      have small:=mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X hk))
      dsimp [D] at hr
      linarith only [small,hr,le_max_right (0:ℝ) b]
    let e:=chartAt ℂ q
    have qs:q∈e.source:=mem_chart_source ℂ q
    have d:DifferentiableAt ℝ (s.position ∘ e.symm) (e q):=(s.regular_charts q (e q) (e.map_source qs)).1.differentiableAt (by simp)
    have dy:=(law e.symm (e q) (by rwa [e.left_inv qs]) d).continuousAt
    have yc:ContinuousAt Y q:=(dy.comp (e.continuousAt qs)).congr (by
      filter_upwards [e.open_source.mem_nhds qs] with p hp
      simp only [Function.comp_apply,e.left_inv hp])
    exact (innerSL ℝ m).continuous.continuousAt.comp (coordinateToEuclidean.continuous.continuousAt.comp yc)
  refine ⟨F,?_,D,dp,fun q h=>by change D≤‖X q‖ at h; change (if D≤‖X q‖ then f q else 0)=f q; simp only [h,ite_true]⟩
  intro C
  let T:=X ⁻¹' closedBall (0:E3) C ∩ {q:s.carrier|D≤‖X q‖}
  have compact:IsCompact T:=(emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const emb.continuous.norm)
  have c:ContinuousOn f T:=fun q h=>(fc q h.2).continuousWithinAt
  obtain ⟨B,hh⟩:=(compact.image_of_continuousOn c).isBounded.subset_closedBall (0:ℝ)
  refine ⟨max 0 B,?_⟩
  intro q hq
  by_cases hr:D≤‖X q‖
  · have qt:q∈T:=⟨mem_closedBall_zero_iff.mpr hq,hr⟩
    have bd:=mem_closedBall_zero_iff.mp (hh (mem_image_of_mem f qt))
    exact (show |F q|≤B by simpa [F,hr,Real.norm_eq_abs] using bd).trans (le_max_right _ _)
  · change |if D≤‖X q‖ then f q else 0|≤_
    simpa only [hr,ite_false,abs_zero] using le_max_left (0:ℝ) B
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_axial_companion_admits_a_global_cutoff_bounded_on_each_ambient_ball
