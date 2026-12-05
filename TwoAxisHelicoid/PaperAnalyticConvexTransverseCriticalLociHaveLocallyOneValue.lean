import TwoAxisHelicoid.PaperNonminimumAnalyticCriticalValueIsTransversallyIsolated
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric

/-- In an analytic planar chart with one positive transverse second derivative,
all nearby stationary points share the central critical value, and every
nonminimum stationary point is locally isolated even among other levels. -/
theorem positive_transverse_analytic_critical_points_have_one_local_value
    {f:ℝ×ℝ→ℝ}{p:ℝ×ℝ}(an:AnalyticAt ℝ f p)
    (pos:0<fderiv ℝ (fun z=>fderiv ℝ f z (0,1)) p (0,1)):
    ∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→f z=f p ∧ (z=p ∨ IsLocalMin f z):=by
  by_cases zero:fderiv ℝ f p=0
  swap
  · filter_upwards [an.fderiv.continuousAt.eventually_ne zero] with z nz dz
    exact (nz dz).elim
  let g:=fun z=>fderiv ℝ f z ((0,1):ℝ×ℝ)
  let ev:((ℝ×ℝ)→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ (0,1)
  have ag:AnalyticAt ℝ g p:=(ev.analyticAt _).comp an.fderiv
  have gz:g p=0:=by dsimp [g];rw [zero];rfl
  obtain ⟨φ,aφ,base,graph,stationary⟩:=analytic_planar_level_is_an_analytic_vertical_graph ag pos.ne'
  let j:=fun t:ℝ=>(t,φ t)
  let h:=f ∘ j
  have aj:AnalyticAt ℝ j p.1:=analyticAt_id.prod aφ
  have orig:j p.1=p:=Prod.ext rfl base
  have hh:AnalyticAt ℝ h p.1:=AnalyticAt.comp (f:=j) (orig.symm ▸ an) aj
  have h0:h p.1=f p:=congrArg f orig
  have crit:∀ᶠ z in 𝓝 p,fderiv ℝ f z=0→z=j z.1:=by
    filter_upwards [graph] with z test dz
    have gp:g z=0:=by dsimp [g];rw [dz];rfl
    exact Prod.ext rfl (test.mp (gp.trans gz.symm))
  rcases hh.deriv.eventually_eq_or_eventually_ne (analyticAt_const (v:=(0:ℝ))) with vanishes|isolated
  · obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (vanishes.and hh.eventually_analyticAt)
    have const:∀ᶠ t in 𝓝 p.1,h t=f p:=by
      filter_upwards [ball_mem_nhds p.1 rp] with t inB
      exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p.1 r).isPreconnected
        (fun u hu=>(ball hu).2.differentiableAt.differentiableWithinAt) (fun u hu=>(ball hu).1)
        inB (mem_ball_self rp)).trans h0
    have part {F:ℝ×ℝ→ℝ}{z:ℝ×ℝ}(df:DifferentiableAt ℝ F z):
        HasDerivAt (fun t=>F (z.1,t)) (fderiv ℝ F z (0,1)) z.2:=
      df.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    have slope:AnalyticAt ℝ (fun z=>fderiv ℝ g z (0,1)) p:=(ev.analyticAt _).comp ag.fderiv
    have dir:∀ᶠ z in 𝓝 p,0<fderiv ℝ g z (0,1):=slope.continuousAt.eventually (lt_mem_nhds pos)
    have lim:Tendsto φ (𝓝 p.1) (𝓝 p.2):=base ▸ aφ.continuousAt.tendsto
    have least:=stationary_vertical_graph_minimizes_on_adjacent_fibers lim (an.eventually_analyticAt.mono fun _ h=>part h.differentiableAt)
      ((ag.eventually_analyticAt.and dir).mono fun _ ⟨h,high⟩=>⟨_,high,part h.differentiableAt⟩) (stationary.mono fun _ eq=>eq.trans gz)
    have lc:=continuous_fst.continuousAt (x:=p) |>.eventually const
    have localLower:∀ᶠ z in 𝓝 p,f p≤f z:=by
      filter_upwards [least,lc] with z bound eq
      exact eq ▸ bound
    filter_upwards [crit,lc,eventually_eventually_nhds.mpr localLower] with z test eq lower dz
    have same:f z=f p:=(congrArg f (test dz)).trans eq
    exact ⟨same,Or.inr (by change ∀ᶠ w in 𝓝 z,f z≤f w;rw [same];exact lower)⟩
  · have alone:∀ᶠ t in 𝓝 p.1,t≠p.1→deriv h t≠0:=eventually_nhdsWithin_iff.mp isolated
    filter_upwards [crit,continuous_fst.continuousAt.eventually alone,continuous_fst.continuousAt.eventually aj.eventually_analyticAt,
      an.eventually_analyticAt] with z test unique analyticj analyticF dz
    have eq:=test dz
    have der:deriv h z.1=0:=by
      have df:HasFDerivAt f (0:(ℝ×ℝ)→L[ℝ]ℝ) (j z.1):=by rw [←eq,←dz];exact analyticF.differentiableAt.hasFDerivAt
      exact (df.comp_hasDerivAt z.1 analyticj.differentiableAt.hasDerivAt).deriv
    have first:z.1=p.1:=by by_contra ne;exact unique ne der
    have zp:z=p:=eq.trans ((congrArg j first).trans orig)
    exact ⟨congrArg f zp,Or.inl zp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_transverse_analytic_critical_points_have_one_local_value
