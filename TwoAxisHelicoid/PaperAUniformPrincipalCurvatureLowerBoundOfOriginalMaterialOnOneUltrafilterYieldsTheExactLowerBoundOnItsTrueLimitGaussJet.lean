import TwoAxisHelicoid.PaperConvergingRegularMaterialCentersHaveAGenuineLimitPatchWithTheFullPrincipalCurvatureLowerBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- A positive lower bound on the curvature of selected material centers
on just one ultrafilter produces a nonflat actual plaque on that filter. -/
theorem a_lower_bound_for_actual_original_material_curvature_yields_a_genuine_same_filter_patch_with_the_full_quantitative_gauss_jet_bound
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(a:ℕ→ℝ)(positive:∀n,0<a n)(p:ℕ→s.carrier){x:E3}
    (conv:Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p n))) (l:Filter ℕ) (𝓝 x))
    {V:Set E3}(R:ℝ)(rp:0<R)(ballV:ball x R⊆V)(B:ℝ)
    (bound:∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {e:ℝ}(low:∀ᶠ n in (l:Filter ℕ),e*a n≤ surfaceCurvatureScale s.position (p n))
    {L:Set E3}(outside:∀y∉L,∃U∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉U):
    ∃(Q:ActualRegularLimitPatch s a l L x)(g:ℂ→ℂ),AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧
      (e/(max 1 (max B (4/R))))*(1+normSq (g 0))^2≤4*‖deriv g 0‖ ∧ ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
        ((max 1 (max B (4/R)))⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
  classical
  let good(n:ℕ):Prop:=dist (a n • coordinateToEuclidean (s.position (p n))) x<R/4 ∧
      (∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B) ∧
      e*a n≤ surfaceCurvatureScale s.position (p n)
  have goodOften:∀ᶠ n in (l:Filter ℕ),good n:=(Metric.tendsto_nhds.mp conv (R/4) (by positivity)).and (bound.and low)
  have selected(n:ℕ):∃j:ℕ,n≤j ∧ good j:=by
    have high:∀ᶠ t in (l:Filter ℕ),n≤t:=finer (eventually_ge_atTop n)
    exact (high.and goodOften).exists
  let j(n:ℕ):ℕ:=if good n then n else (selected n).choose
  have grow(n:ℕ):n≤j n:=by
    dsimp only [j]
    split
    · exact le_rfl
    · exact (selected n).choose_spec.1
  have actual(n:ℕ):good (j n):=by
    dsimp only [j]
    split
    · assumption
    · exact (selected n).choose_spec.2
  have top:Tendsto j atTop atTop:=tendsto_atTop_mono grow tendsto_id
  have conv':Tendsto (fun n=>(a ∘ j) n • coordinateToEuclidean (s.position ((p ∘ j) n))) (l:Filter ℕ) (𝓝 x):=by
    apply conv.congr'
    filter_upwards [goodOften] with n hn
    simp only [Function.comp_apply,j,hn,ite_true]
  obtain ⟨Q,g,ag,nz,dg⟩:=the_genuine_normalized_gauss_patch_of_converging_original_centers_preserves_the_physical_lower_curvature_bound s l finer (a ∘ j) (fun i=>positive _) (p ∘ j)
    conv' R rp ballV B (fun n=>(actual n).1) (fun n=>(actual n).2.1) (fun n=>(actual n).2.2) (L:=L) (by
      intro y hy
      obtain ⟨U,un,miss⟩:=outside y hy
      exact ⟨U,un,top.eventually miss⟩)
  let f(n:ℕ):ℂ→s.carrier:=if good n then Q.parameter n else fun _=>p n
  have df(n:ℕ)(z:ℂ)(hz:z∈ball 0 (1/4096)):DifferentiableAt ℝ (fun w=>a n • s.position (f n w)) z:=by
    by_cases h:good n
    · simpa only [f,h,ite_true,Function.comp_apply,j] using Q.differentiable n z hz
    · simpa only [f,h,ite_false] using (differentiableAt_const (c:=a n • s.position (p n)) (x:=z) (𝕜:=ℝ))
  have eq(n:ℕ)(h:good n):(fun z=> (a ∘ j) n • s.position (Q.parameter n z))=(fun z=>a n • s.position (f n z)):=by
    simp only [Function.comp_apply,j,h,ite_true,f]
  refine ⟨⟨f,Q.position,Q.center,Q.analytic,Q.harmonic,Q.conformal,Q.regular,Q.in_limit,df,
    Q.values.congr_inseparable ?_,Q.derivatives.congr_inseparable ?_⟩,g,ag,nz,dg⟩
  · filter_upwards [goodOften] with n hn z _
    exact .of_eq (congrFun (eq n hn) z)
  · filter_upwards [goodOften] with n hn z _
    exact .of_eq (congrArg (fun F=>fderiv ℝ F z) (eq n hn))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_lower_bound_for_actual_original_material_curvature_yields_a_genuine_same_filter_patch_with_the_full_quantitative_gauss_jet_bound
