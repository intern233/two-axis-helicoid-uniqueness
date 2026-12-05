import TwoAxisHelicoid.PaperTheSignedGaussFieldOfTheWholePointedMinimalPlaneIsRealAnalyticOnEveryHarmonicImmersionChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- A scalar analytic equation for the signed Gauss field on one parameter germ propagates
over all actual charts of the pointed plane. When its Gauss image is dense, the equation holds
on the whole unit sphere. -/
theorem CenteredOriginalPlaneCharts.a_real_analytic_equation_on_one_signed_gauss_germ_holds_on_the_whole_unit_sphere
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)
    {P:E3→ℝ}(analytic:∀n:E3,AnalyticAt ℝ P n){c:ℝ}{u:ℂ}
    (seed:∀ᶠ w in 𝓝 u,P (ν (F w))=c):
    ∀m:E3,‖m‖=1→P m=c:=by
  let K:={p:ℂ|∀ᶠ w in 𝓝 p,P (ν (F w))=c}
  have op:IsOpen K:=isOpen_iff_mem_nhds.mpr (fun _ h=>eventually_eventually_nhds.mpr h)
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
    let H:=fun z:ℂ=>P (ν (coordinateToEuclidean (Q.position z)))
    have fac(t:D):H t=P (ν (F (G t))):=congrArg (P ∘ ν) (A.factor v t).symm
    have pull:∀ᶠ (z:D) in 𝓝 x,H z=c:=by
      filter_upwards [G.continuous.continuousAt.tendsto.eventually (show ∀ᶠ t in 𝓝 (G x),P (ν (F t))=c from ex.symm ▸ wk)] with y eq
      exact (fac y).trans eq
    have germ:∀ᶠ z in 𝓝 (x:ℂ),H z=c:=by
      rw [←isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq x]
      exact pull
    have an:AnalyticOnNhd ℝ H D:=fun z hz=>(analytic _).comp (A.signed_geometric_normal_analytic_on_each_actual_minimal_chart field v z hz)
    have all:=an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=c)) (convex_ball _ _).isPreconnected x.property germ
    change ∀ᶠ t in 𝓝 v,P (ν (F t))=c
    filter_upwards [wo.mem_nhds vw] with t ht
    obtain ⟨d,rfl⟩:=ht
    exact (fac d).symm.trans (all d.property)
  have full:K=univ:=(show IsClopen K from ⟨cl,op⟩).eq_univ ⟨u,seed⟩
  have global(w:ℂ):P (ν (F w))=c:=(show w∈K from full.symm ▸ mem_univ w).self_of_nhds
  have cp:Continuous P:=continuous_iff_continuousAt.mpr (fun n=>(analytic n).continuousAt)
  have sub:closure (ν '' range F)⊆{n|P n=c}:=by
    apply (isClosed_eq cp continuous_const).closure_subset_iff.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact global w
  intro m un
  apply sub
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  obtain ⟨x,hx,near⟩:=dense m un ε ep
  exact ⟨ν x,mem_image_of_mem ν hx,(dist_comm _ _).trans_lt near⟩

/-- Each open parameter window of the nonflat pointed plane has signed normal values with a
nonzero component in every prescribed unit direction. -/
theorem CenteredOriginalPlaneCharts.every_open_nonempty_window_has_a_normal_with_nonzero_component_in_any_direction
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)
    {U:Set ℂ}(op:IsOpen U)(nonempty:U.Nonempty)(m:E3)(un:‖m‖=1):
    ∃u∈U,0 < |inner ℝ (ν (F u)) m|:=by
  by_contra! no
  obtain ⟨x,hx⟩:=nonempty
  let P:=innerSL ℝ m
  have seed:∀ᶠ w in 𝓝 x,P (ν (F w))=0:=by
    filter_upwards [op.mem_nhds hx] with w hw
    exact (real_inner_comm (ν (F w)) m).trans (abs_nonpos_iff.mp (no w hw))
  have impossible:=A.a_real_analytic_equation_on_one_signed_gauss_germ_holds_on_the_whole_unit_sphere field dense (fun n=>P.analyticAt n) seed m un
  change inner ℝ m m=0 at impossible
  rw [real_inner_self_eq_norm_sq,un,one_pow] at impossible
  exact one_ne_zero impossible
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.a_real_analytic_equation_on_one_signed_gauss_germ_holds_on_the_whole_unit_sphere
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.every_open_nonempty_window_has_a_normal_with_nonzero_component_in_any_direction
