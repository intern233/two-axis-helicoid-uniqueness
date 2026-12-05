import TwoAxisHelicoid.PaperEveryLocalMinimalChartOfTheNonflatPointedPlaneCrossesBothSidesOfItsCenterHeightInEveryPhysicalDirection
import TwoAxisHelicoid.PaperARealAnalyticObservableNonzeroAtOneEndpointOfACompactArcCanVanishOnThatEntireArcAtOnlyFinitelyManyHeightLevelsBetweenItsEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- For any physical height and any nontrivial real analytic condition on the sphere, the
exact levels on which the condition holds at every point are locally finite. -/
theorem CenteredOriginalPlaneCharts.only_finitely_many_exact_heights_in_a_compact_window_force_an_analytic_gauss_equation_on_the_whole_level
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(cf:Continuous F){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)
    (dense:∀m:E3,‖m‖=1→∀ε>0,∃x∈range F,dist (ν x) m<ε)
    (T:E3→L[ℝ]ℝ)(surj:Surjective (T ∘ F))(P:E3→ℝ)(analytic:∀n:E3,AnalyticAt ℝ P n)
    (nonzero:∃n:E3,‖n‖=1 ∧ P n≠0){K:Set ℝ}(compact:IsCompact K):
    {t∈K | ∀u:ℂ,T (F u)=t → P (ν (F u))=0}.Finite:=by
  classical
  let bad:={t:ℝ|∀u:ℂ,T (F u)=t → P (ν (F u))=0}
  have localFin(H:ℝ):∃U:Set ℝ,IsOpen U ∧ H∈U ∧ (U∩bad).Finite:=by
    obtain ⟨u,hu⟩:=surj H
    change T (F u)=H at hu
    let Q:=A.disk u
    let D:=ball (0:ℂ) (A.radius u)
    let G:=A.parameter u
    let pos:=coordinateToEuclidean ∘ Q.position
    let h:=T ∘ pos
    let g:=P ∘ ν ∘ pos
    have fac(w:D):pos w=F (G w):=(A.factor u w).symm
    obtain ⟨⟨x,hx,low⟩,⟨v,hv,high⟩⟩:=A.every_actual_minimal_chart_of_a_height_surjective_pointed_plane_crosses_both_sides_of_its_center_height u T surj
    change h x<T (F u) at low
    change T (F u)<h v at high
    rw [hu] at low high
    let V:={w:ℂ|H<T (F w)}∩range G
    have vo:IsOpen V:=(isOpen_lt continuous_const (T.continuous.comp cf)).inter (A.open_embedding u).isOpen_range
    have gv:G ⟨v,hv⟩∈V:=⟨high.trans_eq (congrArg T (fac ⟨v,hv⟩)),mem_range_self _⟩
    have existsY:∃w∈V,P (ν (F w))≠0:=by
      by_contra! none
      have seed:∀ᶠ w in 𝓝 (G ⟨v,hv⟩),P (ν (F w))=0:=eventually_of_mem (vo.mem_nhds gv) (fun _ hw=>none _ hw)
      obtain ⟨n,un,non⟩:=nonzero
      exact non (A.a_real_analytic_equation_on_one_signed_gauss_germ_holds_on_the_whole_unit_sphere field dense analytic seed n un)
    obtain ⟨w,hw,ne⟩:=existsY
    obtain ⟨y,eq⟩:=hw.2
    let f:=AffineMap.lineMap (k:=ℝ) x (y:ℂ)
    have at0:f 0=x:=AffineMap.lineMap_apply_zero _ _
    have at1:f 1=y:=AffineMap.lineMap_apply_one _ _
    have ina(t:ℝ)(ht:t∈Icc 0 1):f t∈D:=(convex_ball (0:ℂ) (A.radius u)).lineMap_mem hx y.property ht
    have af(t:ℝ):AnalyticAt ℝ (fun t:ℝ=>f t) t:=by
      simp only [f,AffineMap.lineMap_apply_module']
      exact (analyticAt_id.smul analyticAt_const).add analyticAt_const
    have ah(t:ℝ)(ht:t∈Icc 0 1):AnalyticAt ℝ (h ∘ f) t:=(T.analyticAt _).comp ((coordinateToEuclidean.analyticAt _).comp ((Q.analytic _ (ball_subset_ball (A.small u).le (ina t ht))).comp (af t)))
    have ag(t:ℝ)(ht:t∈Icc 0 1):AnalyticAt ℝ (g ∘ f) t:=(analytic _).comp ((A.signed_geometric_normal_analytic_on_each_actual_minimal_chart field u _ (ina t ht)).comp (af t))
    have yi:pos y=F w:=(fac y).trans (congrArg F eq)
    have gz:(g ∘ f) 1≠0:=by simpa only [g,comp_apply,at1,yi] using ne
    have finite:=a_nonzero_real_analytic_observable_on_a_compact_arc_can_miss_only_finitely_many_exact_height_levels_between_the_endpoint_heights (h ∘ f) (g ∘ f) (fun t ht=>(ah t ht).continuousAt.continuousWithinAt) ag gz
    refine ⟨Ioo (h x) (h y),isOpen_Ioo,⟨low,?_⟩,finite.subset ?_⟩
    · change H<T (pos y)
      rw [yi];exact hw.1
    · rintro a ⟨inside,fail⟩
      refine ⟨by simpa only [comp_apply,at0,at1] using (Ioo_subset_Icc_self inside),?_⟩
      intro t ht exactHeight
      let k:D:=⟨f t,ina t ht⟩
      have actual:T (F (G k))=a:=(congrArg T (fac k)).symm.trans exactHeight
      exact (congrArg (P ∘ ν) (fac k)).trans (fail (G k) actual)
  choose U op within fin using localFin
  obtain ⟨I,cover⟩:=compact.elim_finite_subcover U op (fun t _=>mem_iUnion.mpr ⟨t,within t⟩)
  apply (I.finite_toSet.biUnion (fun t _=>fin t)).subset
  intro t ht
  obtain ⟨j,hj,h⟩:=mem_iUnion₂.mp (cover ht.1)
  exact mem_iUnion₂.mpr ⟨j,hj,h,ht.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.only_finitely_many_exact_heights_in_a_compact_window_force_an_analytic_gauss_equation_on_the_whole_level
