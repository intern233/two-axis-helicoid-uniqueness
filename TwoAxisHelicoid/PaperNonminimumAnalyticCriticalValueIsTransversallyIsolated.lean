import TwoAxisHelicoid.PaperAnalyticVerticalCriticalGraphInProductCoordinates
import TwoAxisHelicoid.PaperTransversallyConvexCriticalFiberMinimizesLocally
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology

/-- If an analytic planar critical level lacks a local minimum and has
a strictly positive transverse Hessian direction, its points that are
stationary in that direction are isolated on the specified level. -/
theorem nonminimum_analytic_critical_level_is_transversally_isolated
    {f:ℝ×ℝ→ℝ}{p:ℝ×ℝ}(an:AnalyticAt ℝ f p)
    (zero:fderiv ℝ f p (0,1)=0)
    (pos:0<fderiv ℝ (fun z=>fderiv ℝ f z (0,1)) p (0,1))(notmin:¬IsLocalMin f p):
    ∀ᶠ z in 𝓝 p,f z=f p→fderiv ℝ f z (0,1)=0→z=p:=by
  let g:=fun z=>fderiv ℝ f z ((0,1):ℝ×ℝ)
  let ev:((ℝ×ℝ)→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (0,1)
  have ag:AnalyticAt ℝ g p:=(ev.analyticAt _).comp an.fderiv
  have gzero:g p=0:=zero
  obtain ⟨φ,aφ,base,graph,stationary⟩:=analytic_planar_level_is_an_analytic_vertical_graph ag pos.ne'
  have lift:AnalyticAt ℝ (fun t:ℝ=>(t,φ t)) p.1:=analyticAt_id.prod aφ
  have orig:(p.1,φ p.1)=p:=Prod.ext rfl base
  have atParam:AnalyticAt ℝ f (p.1,φ p.1):=by rwa [orig]
  have germ:AnalyticAt ℝ (fun t=>f (t,φ t)) p.1:=AnalyticAt.comp (f:=fun t=>(t,φ t)) atParam lift
  rcases germ.eventually_eq_or_eventually_ne (analyticAt_const (v:=f p)) with constant|isolated
  · exfalso
    apply notmin
    have hdir {F:ℝ×ℝ→ℝ}{z:ℝ×ℝ}(diff:DifferentiableAt ℝ F z):
        HasDerivAt (fun t=>F (z.1,t)) (fderiv ℝ F z (0,1)) z.2:=by
      exact diff.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have slope:AnalyticAt ℝ (fun z=>fderiv ℝ g z (0,1)) p:=(ev.analyticAt _).comp ag.fderiv
    have near:∀ᶠ z in 𝓝 p,0<fderiv ℝ g z (0,1):=slope.continuousAt.eventually (lt_mem_nhds pos)
    have lim:Tendsto φ (𝓝 p.1) (𝓝 p.2):=base ▸ aφ.continuousAt.tendsto
    have least:=stationary_vertical_graph_minimizes_on_adjacent_fibers lim (an.eventually_analyticAt.mono fun _ h=>hdir h.differentiableAt)
      ((ag.eventually_analyticAt.and near).mono fun _ ⟨h,high⟩=>⟨_,high,hdir h.differentiableAt⟩) (stationary.mono fun _ eq=>eq.trans gzero)
    filter_upwards [least,continuous_fst.continuousAt.eventually constant] with z le same
    exact same ▸ le
  · have isol:∀ᶠ t in 𝓝 p.1,t≠p.1→f (t,φ t)≠f p:=eventually_nhdsWithin_iff.mp isolated
    filter_upwards [graph,continuous_fst.continuousAt.eventually isol] with z id unique
    intro level dz
    have y:z.2=φ z.1:=id.mp (show g z=g p from dz.trans gzero.symm)
    have eq:z=(z.1,φ z.1):=Prod.ext rfl y
    have first:z.1=p.1:=by
      by_contra diff
      exact unique diff ((congrArg f eq).symm.trans level)
    exact Prod.ext first (y.trans ((congrArg φ first).trans base))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonminimum_analytic_critical_level_is_transversally_isolated

