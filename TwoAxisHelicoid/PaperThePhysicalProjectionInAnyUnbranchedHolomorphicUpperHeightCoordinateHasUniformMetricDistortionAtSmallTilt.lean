import TwoAxisHelicoid.PaperGenuineConformalCollarChartsHaveUniformProjectedDifferentialBoundsAtSmallTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- Express the true horizontal physical projection in any locally
unbranched holomorphic branch of the puncture. The physical normal
bound gives a genuine, point-dependent positive two-sided speed. -/
theorem the_actual_planar_projection_in_a_noncritical_holomorphic_height_parameter_has_uniform_local_metric_distortion
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (J:ℂ→M){w:ℂ}(src:∀ᶠ v in 𝓝 w,J v∈d.source)
    (analytic:AnalyticAt ℂ (d ∘ J) w)(noncrit:deriv (d ∘ J) w≠0)
    (tilt:‖N (J w)-m‖≤1/2 ∨ ‖N (J w)+m‖≤1/2):
    let F:=fun v:ℂ=>P (J v:E3)
    ContDiffAt ℝ ∞ F w ∧ Injective (fderiv ℝ F w) ∧ ∃c:ℝ,0<c ∧ ∀v:ℂ,c/2*‖v‖≤‖fderiv ℝ F w v‖ ∧ ‖fderiv ℝ F w v‖≤c*‖v‖:=by
  intro F
  let g:=d ∘ J
  let Y:=fun v:ℂ=>P (d.symm v:E3)
  have mem:=mem_of_mem_nhds src
  have angle:‖N (d.symm (g w))-m‖≤1/2 ∨ ‖N (d.symm (g w))+m‖≤1/2:=by change ‖N (d.symm (d (J w)))-m‖≤1/2 ∨ ‖N (d.symm (d (J w)))+m‖≤1/2;rwa [d.left_inv mem]
  obtain ⟨sy,c,cp,est⟩:=a_true_round_collar_coordinate_at_small_physical_tilt_has_a_uniform_projection_condition_number s hs j jp normal hS d atlas mu P iso (d.map_source mem) angle
  have germ:F=ᶠ[𝓝 w]Y ∘ g:=src.mono (fun v hv=>by change P (J v:E3)=P (d.symm (d (J v)):E3);rw [d.left_inv hv])
  have sg:ContDiffAt ℝ ∞ g w:=(analytic.contDiffAt (n:=∞)).restrict_scalars ℝ
  have sm:ContDiffAt ℝ ∞ F w:=(sy.comp w sg).congr_of_eventuallyEq germ
  have eq:fderiv ℝ F w=(fderiv ℝ Y (g w)).comp (fderiv ℝ g w):=germ.fderiv_eq.trans (fderiv_comp w (sy.differentiableAt (by simp)) (sg.differentiableAt (by simp)))
  let v0:=deriv g w
  have vp:0<‖v0‖:=norm_pos_iff.mpr noncrit
  have speed(v:ℂ):‖fderiv ℝ g w v‖=‖v‖*‖v0‖:=by
    rw [(analytic.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact norm_mul v v0
  have whole(v:ℂ):c*‖v0‖/2*‖v‖≤‖fderiv ℝ F w v‖ ∧ ‖fderiv ℝ F w v‖≤c*‖v0‖*‖v‖:=by
    have bound:=est (fderiv ℝ g w v)
    rw [speed] at bound
    rw [eq,ContinuousLinearMap.comp_apply]
    rw [show c*‖v0‖/2*‖v‖=c/2*(‖v‖*‖v0‖) by ring,show c*‖v0‖*‖v‖=c*(‖v‖*‖v0‖) by ring]
    exact bound
  have pos:=mul_pos cp vp
  have inj:Injective (fderiv ℝ F w):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro v killed
    by_contra vn
    have low:=(whole v).1
    rw [killed,norm_zero] at low
    exact (not_lt_of_ge low) (mul_pos (half_pos pos) (norm_pos_iff.mpr vn))
  exact ⟨sm,inj,c*‖v0‖,pos,whole⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_planar_projection_in_a_noncritical_holomorphic_height_parameter_has_uniform_local_metric_distortion
