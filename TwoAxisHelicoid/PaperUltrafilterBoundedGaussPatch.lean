import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped ContDiff Topology RealInnerProductSpace

/-- Eventual bounds on the chosen ultrafilter suffice for a finite-Gauss
patch along that same ultrafilter. Reindex only its discarded indices. -/
theorem ultrafilter_bounded_actual_gauss_patch (s:PaperSurface)
    (l:Ultrafilter ℕ) (finer:(l:Filter ℕ)≤atTop)
    (a:ℕ→ℝ) (positive:∀n,0<a n) (p:ℕ→s.carrier) {x:E3}
    (conv:Tendsto (fun n=>a n • coordinateToEuclidean (s.position (p n))) atTop (𝓝 x))
    {V:Set E3} (R:ℝ) (rp:0<R) (ballV:ball x R⊆V) (B:ℝ)
    (bound:∀ᶠ n in (l:Filter ℕ),∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {L:Set E3} (outside:∀y∉L,∃U∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉U):
    ∃(Q:ActualRegularLimitPatch s a l L x)(g:ℂ→ℂ),AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧
      (∀z∈ball 0 (1/4096),‖g z‖≤6) ∧ ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
        ((max 1 (max B (4/R)))⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
  classical
  let good(n:ℕ):Prop:=∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B
  have selected(n:ℕ):∃j:ℕ,n≤j ∧ good j:=by
    have high:∀ᶠ t in (l:Filter ℕ),n≤t:=finer (eventually_ge_atTop n)
    exact (high.and bound).exists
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
  obtain ⟨Q,g,ag,gb,dg⟩:=paper_uniform_scale_actual_bounded_gauss_patch s l finer (a ∘ j)
    (fun n=>positive (j n)) (p ∘ j) (conv.comp top) R rp ballV B (Eventually.of_forall actual) (L:=L) (by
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
    Q.values.congr_inseparable ?_,Q.derivatives.congr_inseparable ?_⟩,g,ag,gb,dg⟩
  · filter_upwards [bound] with n hn z _
    exact .of_eq (congrFun (eq n hn) z)
  · filter_upwards [bound] with n hn z _
    exact .of_eq (congrArg (fun F=>fderiv ℝ F z) (eq n hn))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ultrafilter_bounded_actual_gauss_patch
