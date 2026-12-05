import TwoAxisHelicoid.PaperTheActualNormalsOfEveryProperlyEmbeddedUnmarkedMinimalPuncturedTorusApproachEveryPointOfTheUnitSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem stereographic_norm_preserves_order_of_the_vertical_normal_coordinate {n m:E3}
    (hn:‖n‖=1) (hm:‖m‖=1) (ln:n 2<1) (lm:m 2<1):
    ‖stereoGauss n‖≤‖stereoGauss m‖ ↔ n 2 ≤ m 2 := by
  have nn:n≠e3:=fun eq=>by rw [eq] at ln;norm_num [e3,coordinateToEuclidean] at ln
  have mn:m≠e3:=fun eq=>by rw [eq] at lm;norm_num [e3,coordinateToEuclidean] at lm
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),stereoGauss_norm_sq hn nn,stereoGauss_norm_sq hm mn,
    div_le_div_iff₀ (sub_pos.mpr ln) (sub_pos.mpr lm)]
  constructor <;> intro h <;> nlinarith

/-- At every nonnorth point, a local maximum of the vertical coordinate
of the prescribed physical normal implies a whole constant neighborhood. -/
theorem the_vertical_component_of_the_true_original_normal_has_the_local_maximum_plateau_property_below_one
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (p:M) (low:(N (p:E3)) 2<1)
    (maximum:IsLocalMax (fun x:M=>(N (x:E3)) 2) p):
    ∀ᶠ x:M in 𝓝 p,(N (x:E3)) 2=(N (p:E3)) 2 := by
  let _:=S
  let _:=hS.1
  let e:=chartAt ℂ p
  let w:=e p
  let F:=fun z=>N (e.symm z:E3)
  let G:=paperChartGauss N e
  have hs:p∈e.source:=mem_chart_source ℂ p
  have ht:w∈e.target:=e.map_source hs
  have hp:e.symm w=p:=e.left_inv hs
  have he:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ p)
  have nc:Continuous (fun q:M=>N (q:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  have cont:ContinuousAt F w:=nc.continuousAt.comp (e.continuousAt_symm ht)
  have co (j:Fin 3):ContinuousAt (fun z=>(F z) j) w:=(_root_.PiLp.continuous_apply 2 _ j).continuousAt.comp cont
  have fw:F w=N (p:E3):=congrArg (fun q:M=>N (q:E3)) hp
  have nw:(F w) 2<1:=fw ▸ low
  have gc:ContinuousAt G w:=by
    change ContinuousAt (fun z=>((F z 0:ℂ)+I*(F z 1:ℂ))/(1-(F z 2:ℂ))) w
    apply ((Complex.continuous_ofReal.continuousAt.comp (co 0)).add (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (co 1)))).div
      (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp (co 2)))
    change (1:ℂ)-((F w) 2:ℂ)≠0
    intro eq
    have re:=congrArg Complex.re eq
    simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at re
    linarith
  have an:AnalyticAt ℂ G w:=(paper_chart_forms_regular raw hS normal.continuous normal.unit e he w ht).2.1.analyticAt gc
  have below:∀ᶠ z in 𝓝 w,(F z) 2<1:=(co 2).tendsto.eventually (gt_mem_nhds nw)
  have t:Tendsto e.symm (𝓝 w) (𝓝 p):=hp ▸ (e.continuousAt_symm ht).tendsto
  have mx:IsLocalMax (norm ∘ G) w:=by
    filter_upwards [below,t.eventually maximum] with z nz mz
    change ‖stereoGauss (F z)‖≤‖stereoGauss (F w)‖
    apply (stereographic_norm_preserves_order_of_the_vertical_normal_coordinate (normal.unit _ (e.symm z).property) (normal.unit _ (e.symm w).property) nz nw).mpr
    rw [hp];exact mz
  have cg:=Complex.eventually_eq_of_isLocalMax_norm (an.eventually_analyticAt.mono fun _ h=>h.differentiableAt) mx
  have eq:∀ᶠ z in 𝓝 w,(F z) 2=(F w) 2:=by
    filter_upwards [below,cg] with z nz gz
    have ne:‖stereoGauss (F z)‖=‖stereoGauss (F w)‖:=congrArg norm gz
    apply le_antisymm
    · exact (stereographic_norm_preserves_order_of_the_vertical_normal_coordinate (normal.unit _ (e.symm z).property) (normal.unit _ (e.symm w).property) nz nw).mp ne.le
    · exact (stereographic_norm_preserves_order_of_the_vertical_normal_coordinate (normal.unit _ (e.symm w).property) (normal.unit _ (e.symm z).property) nw nz).mp ne.ge
  filter_upwards [(e.continuousAt hs).eventually eq,e.open_source.mem_nhds hs] with q result src
  change (N (e.symm (e q):E3)) 2=(N (e.symm w:E3)) 2 at result
  rwa [e.left_inv src,hp] at result
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_vertical_component_of_the_true_original_normal_has_the_local_maximum_plateau_property_below_one
