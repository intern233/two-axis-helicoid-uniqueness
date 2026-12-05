import TwoAxisHelicoid.PaperAProperNonflatActualPointedMinimalPlaneHitsEveryTranslatedPlaneAndDoesSoUniformlyInDirectionOnBoundedParameterDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Local affine equations on the geometric limiting immersion propagate over the
whole geodesic parameter plane via its genuine open harmonic minimal charts. -/
theorem CenteredOriginalPlaneCharts.affine_height_unique_continuation
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(T:E3→L[ℝ]ℝ)(h:ℝ){u:ℂ}
    (seed:∀ᶠ z in 𝓝 u,T (F z)=h):∀v,T (F v)=h:=by
  let K:={p:ℂ|∀ᶠ z in 𝓝 p,T (F z)=h}
  have op:IsOpen K:=by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact eventually_eventually_nhds.mpr hp
  have cl:IsClosed K:=by
    apply isClosed_of_closure_subset
    intro v hv
    let Q:=A.disk v
    let D:=ball (0:ℂ) (A.radius v)
    let p:D:=⟨0,mem_ball_self (A.positive v)⟩
    let G:=A.parameter v
    let W:=range G
    have wo:IsOpen W:=(A.open_embedding v).isOpen_range
    have vw:v∈W:=(A.center v) ▸ mem_range_self p
    obtain ⟨w,ww,wk⟩:=mem_closure_iff.mp hv W wo vw
    obtain ⟨x,ex⟩:=ww
    let H:=fun z:ℂ=>T (coordinateToEuclidean (Q.position z))
    have fac(t:D):H t=T (F (G t)):=congrArg T (A.factor v t).symm
    have pull:∀ᶠ (z:D) in 𝓝 x,H z=h:=by
      filter_upwards [G.continuous.continuousAt.tendsto.eventually (show ∀ᶠ t in 𝓝 (G x),T (F t)=h from ex.symm ▸ wk)] with y eq
      exact (fac y).trans eq
    have germ:∀ᶠ z in 𝓝 (x:ℂ),H z=h:=by
      rw [←isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq x]
      exact pull
    have analytic:AnalyticOnNhd ℝ H D:=fun z hz=> _root_.HarmonicAt.analyticAt (((Q.harmonic z (ball_subset_ball (A.small v).le hz)).comp_CLM coordinateToEuclidean).comp_CLM T)
    have all:=analytic.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=h)) (convex_ball _ _).isPreconnected x.property germ
    change ∀ᶠ t in 𝓝 v,T (F t)=h
    filter_upwards [wo.mem_nhds vw] with t ht
    obtain ⟨d,rfl⟩:=ht
    exact (fac d).symm.trans (all d.property)
  have full:K=univ:=(show IsClopen K from ⟨cl,op⟩).eq_univ ⟨u,seed⟩
  intro v
  have g:v∈K:=full.symm ▸ mem_univ v
  exact g.self_of_nhds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.affine_height_unique_continuation
