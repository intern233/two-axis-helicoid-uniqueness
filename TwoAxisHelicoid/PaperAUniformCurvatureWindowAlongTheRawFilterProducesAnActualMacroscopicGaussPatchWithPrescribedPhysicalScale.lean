import TwoAxisHelicoid.PaperUniformBoundedActualGaussPatch
import TwoAxisHelicoid.PaperMaterialNonflatPlaqueOnSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped ContDiff Manifold Topology RealInnerProductSpace

theorem a_curvature_window_only_along_the_same_atlas_ultrafilter_still_produces_a_normalized_actual_bounded_gauss_patch
    (s:PaperSurface)(l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)
    (a:ℕ→ℝ)(ap:∀i,0<a i)(p:ℕ→s.carrier){x:E3}
    (conv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 x))
    {R:ℝ}(rp:0<R)(B:ℝ)
    (bound:∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈ball x R →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B)
    {L:Set E3}(miss:∀y∉L,∃V∈𝓝 y,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(Q:ActualRegularLimitPatch s a l L x)(g:ℂ→ℂ),AnalyticOnNhd ℂ g (ball 0 (1/4096)) ∧
      (∀z∈ball 0 (1/4096),‖g z‖≤6) ∧ ∀z∈ball 0 (1/4096),HasFDerivAt Q.position
        ((max 1 (max B (4/R)))⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1)) z := by
  classical
  let good i:=∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈ball x R →
      surfaceCurvatureScale (fun w=>a i • s.position w) q≤B
  have selected(i:ℕ):∃j:ℕ,i≤j ∧ good j:=(Filter.Eventually.and (finer (eventually_ge_atTop i)) bound).exists
  let j(i:ℕ):ℕ:=if good i then i else (selected i).choose
  have rise(i:ℕ):i≤j i:=by dsimp only [j];split <;> first | exact le_rfl | exact (selected i).choose_spec.1
  have actual(i:ℕ):good (j i):=by dsimp only [j];split <;> first | assumption | exact (selected i).choose_spec.2
  have grow:Tendsto j atTop atTop:=tendsto_atTop_mono rise tendsto_id
  obtain ⟨Q,g,ag,gb,der⟩:=paper_uniform_scale_actual_bounded_gauss_patch s l finer (a ∘ j) (fun i=>ap _) (p ∘ j)
    (conv.comp grow) R rp (Subset.rfl : ball x R ⊆_) B (.of_forall actual) (L:=L) (by
      intro y hy
      obtain ⟨V,vn,outside⟩:=miss y hy
      exact ⟨V,vn,grow.eventually outside⟩)
  let f(i:ℕ):ℂ→s.carrier:=if good i then Q.parameter i else fun _=>p i
  have df(i:ℕ)(z:ℂ)(hz:z∈ball 0 (1/4096)):DifferentiableAt ℝ (fun w=>a i • s.position (f i w)) z:=by
    by_cases hi:good i
    · simpa only [f,hi,ite_true,Function.comp_apply,j] using Q.differentiable i z hz
    · simpa only [f,hi,ite_false] using (differentiableAt_const (c:=a i • s.position (p i)) (x:=z) (𝕜:=ℝ))
  have eq(i:ℕ)(hi:good i):(fun z=>(a ∘ j) i • s.position (Q.parameter i z))=(fun z=>a i • s.position (f i z)):=by
    simp only [Function.comp_apply,j,hi,ite_true,f]
  refine ⟨⟨f,Q.position,Q.center,Q.analytic,Q.harmonic,Q.conformal,Q.regular,Q.in_limit,df,
    Q.values.congr_inseparable ?_,Q.derivatives.congr_inseparable ?_⟩,g,ag,gb,der⟩
  · filter_upwards [bound] with i hi z _
    exact .of_eq (congrFun (eq i hi) z)
  · filter_upwards [bound] with i hi z _
    exact .of_eq (congrArg (fun F=>fderiv ℝ F z) (eq i hi))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_curvature_window_only_along_the_same_atlas_ultrafilter_still_produces_a_normalized_actual_bounded_gauss_patch
