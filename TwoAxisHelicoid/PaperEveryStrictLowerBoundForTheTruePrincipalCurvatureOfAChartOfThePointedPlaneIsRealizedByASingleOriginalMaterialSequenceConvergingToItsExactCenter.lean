import TwoAxisHelicoid.PaperTruePrincipalCurvatureOfEveryCenteredPointedMinimalChartIsAtMostAnyUniformUpperBoundOnTheOriginalMaterialInArbitrarilySmallSpatialWindows
import TwoAxisHelicoid.PaperTheSignedGaussFieldOfTheWholePointedMinimalPlaneIsRealAnalyticOnEveryHarmonicImmersionChart
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- Each strict positive lower threshold for the true principal curvature of a pointed
minimal chart is represented on one original material sequence approaching its exact
center along the original filter. -/
theorem CenteredOriginalPlaneCharts.every_strict_lower_bound_for_the_actual_limiting_principal_curvature_is_represented_on_original_material_approaching_the_exact_point
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(fine:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let κ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
      Tendsto (fun i=>N (X (w i))) (l:Filter ℕ) (𝓝 (ν x))) →
    ∀u:ℂ,∀k≥0,k<chartCurvatureScale (A.disk u).position 0 →
      ∃v:ℕ→s.carrier,Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F u)) ∧ ∀ᶠ i in (l:Filter ℕ),k<κ i (v i):=by
  classical
  intro X Z κ trace desc u k kn below
  let Q:=A.disk u
  let p:ball (0:ℂ) (A.radius u):=⟨0,mem_ball_self (A.positive u)⟩
  let H:=coordinateToEuclidean ∘ Q.position
  let G:=ν ∘ H
  have zero:H 0=F u:=(A.factor u p).symm.trans (congrArg F (A.center u))
  have id(i:ℕ)(w:s.carrier):coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)=Z i w:=by simp only [Z,X,centeredCurvatureDilation,comp_apply,map_smul,map_sub]
  have label(z:ℂ)(hz:z∈ball 0 Q.radius):Tendsto (fun i=>N (X (Q.parameter i z))) (l:Filter ℕ) (𝓝 (G z)):=by
    let w:=fun i=>Q.parameter i z
    have cv:Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 (H z)):=(coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at hz)).congr' (Eventually.of_forall fun i=>id i _)
    have hx:H z∈range F:=trace.symm ▸ materialSetTrace_contains_marked_limit (Eventually.of_forall fun i=>mem_range_self (w i)) cv
    exact desc _ hx w cv
  have cG:ContinuousAt G 0:=(A.signed_geometric_normal_analytic_on_each_actual_minimal_chart field u 0 (mem_ball_self (A.positive u))).continuousAt
  have all(r:ℝ)(rp:0<r):∀ᶠ i in (l:Filter ℕ),∃w:s.carrier,dist (Z i w) (F u)<r ∧ k<κ i w:=by
    rcases l.em (fun i=>∃w:s.carrier,dist (Z i w) (F u)<r ∧ k<κ i w) with yes|no
    · exact yes
    · apply False.elim (below.not_ge ?_)
      apply Q.principal_curvature_le_any_upper_bound_on_original_material_in_one_spatial_window bp normal cG label rp kn
      filter_upwards [no] with i miss w near
      exact le_of_not_gt (fun bad=>miss ⟨w,by simpa only [id,←zero,H,comp_apply] using near,bad⟩)
  let r:=fun t:ℕ=>1/((t:ℝ)+1)
  have rp(t:ℕ):0<r t:=by dsimp only [r];positivity
  let P:=fun t i=>∃w:s.carrier,dist (Z i w) (F u)<r t ∧ k<κ i w
  obtain ⟨j,lim,good⟩:=diverging_diagonal_of_eventually_each fine P (fun t=>all _ (rp t))
  let v:=fun i=>if h:P (j i) i then h.choose else q i
  have info:∀ᶠ i in (l:Filter ℕ),dist (Z i (v i)) (F u)<r (j i) ∧ k<κ i (v i):=good.mono fun i h=>by simpa only [v,dite_eq_left h] using h.choose_spec
  refine ⟨v,Metric.tendsto_nhds.mpr ?_,info.mono fun _ h=>h.2⟩
  intro ε ep
  exact (info.and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp lim).eventually_lt_const ep)).mono fun _ h=>h.1.1.trans h.2

/-- Any reciprocal bound on sampled original curvatures in a pointed region is also
a sharp pointwise bound on the true analytic minimal charts of the limiting plane. -/
theorem CenteredOriginalPlaneCharts.pointed_equatorial_curvature_bound_for_original_seeds_bounds_the_principal_curvature_of_the_whole_limiting_plane_in_that_cone
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(fine:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    let κ:=fun i=>surfaceCurvatureScale (fun w=>b i • s.position w)
    range F=materialSetTrace l (fun i=>range (Z i)) →
    (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
      Tendsto (fun i=>N (X (w i))) (l:Filter ℕ) (𝓝 (ν x))) →
    ∀(n:E3)(γ D:ℝ),
    (∀x:E3,D<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀(v:ℕ→s.carrier){k:ℝ},
      Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 x) → (∀ᶠ i in (l:Filter ℕ),k≤κ i (v i)) → γ*‖x‖*k≤1) →
    ∀u:ℂ,D<‖F u‖ → |inner ℝ (F u) n|<γ*‖F u‖ → γ*‖F u‖*chartCurvatureScale (A.disk u).position 0≤1:=by
  intro X Z κ trace desc n γ D cone u outside angle
  by_contra! high
  have pos:0<γ*‖F u‖:=(abs_nonneg _).trans_lt angle
  have low:1/(γ*‖F u‖)<chartCurvatureScale (A.disk u).position 0:=(div_lt_iff₀ pos).mpr (by rwa [mul_comm])
  obtain ⟨k,above,below⟩:=exists_between low
  obtain ⟨v,cv,marked⟩:=A.every_strict_lower_bound_for_the_actual_limiting_principal_curvature_is_represented_on_original_material_approaching_the_exact_point fine bp normal field trace desc u k ((one_div_pos.mpr pos).trans above).le below
  have bound:=cone (F u) outside angle v cv (marked.mono fun _ h=>h.le)
  exact ((div_lt_iff₀ pos).mp above).not_ge (by rwa [mul_comm])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.every_strict_lower_bound_for_the_actual_limiting_principal_curvature_is_represented_on_original_material_approaching_the_exact_point
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.pointed_equatorial_curvature_bound_for_original_seeds_bounds_the_principal_curvature_of_the_whole_limiting_plane_in_that_cone

