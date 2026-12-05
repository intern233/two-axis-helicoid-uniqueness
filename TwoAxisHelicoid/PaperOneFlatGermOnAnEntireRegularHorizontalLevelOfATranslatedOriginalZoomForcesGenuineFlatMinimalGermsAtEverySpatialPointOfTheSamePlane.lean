import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In a regular level, uniform charts are needed only about material
marks which already carry a planar germ. Their lower rim distance may
depend on the spatial neighborhood. -/
theorem one_genuine_flat_germ_fills_its_entire_horizontal_level_if_original_chart_rims_are_uniform_locally
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {n:E3}(un:‖n‖=1)(h:ℝ)
    (charts:∀x:E3,inner ℝ n x=h→∃ε>0,∃d>0,∀y∈ball x ε,
      HasCenteredOriginalFlatGerm s q b l n h y →
      ∃Q:CenteredOriginalLimitDisk s q b l,coordinateToEuclidean (Q.position 0)=y ∧
        ∃r>0,r<Q.radius ∧ InjOn Q.position (ball 0 r) ∧
          ∀z∈sphere (0:ℂ) r,d≤dist (coordinateToEuclidean (Q.position z)) y)
    {x:E3}(same:inner ℝ n x=h)(seed:HasCenteredOriginalFlatGerm s q b l n h x) :
    ∀y:E3,inner ℝ n y=h→HasCenteredOriginalFlatGerm s q b l n h y := by
  let P:Set E3:={v|inner ℝ n v=h}
  have cv:IsPreconnected P:=((convex_singleton h).linear_preimage (innerSL ℝ n).toLinearMap).isPreconnected
  let _ : PreconnectedSpace P:=isPreconnected_iff_preconnectedSpace.mp cv
  let G:Set P:={z|HasCenteredOriginalFlatGerm s q b l n h z.val}
  have extend(x:P):∃ε>0,∃d>0,∀y:P,dist y x<ε→y∈G→∀z:P,dist z y<d→z∈G:=by
    obtain ⟨ε,ep,d,dp,use⟩:=charts x x.property
    refine ⟨ε,ep,d,dp,?_⟩
    intro y near germ z close
    obtain ⟨Q,atY,r,rp,rd,inj,rim⟩:=use y near germ
    have g:HasCenteredOriginalFlatGerm s q b l n h (coordinateToEuclidean (Q.position 0)):=atY ▸ germ
    exact Q.a_genuine_flat_germ_extends_to_every_coplanar_point_inside_its_true_rim_chord bp un rp rd dp inj
      (by simpa only [atY] using rim) g z z.property (atY ▸ close)
  have opened:IsOpen G:=Metric.isOpen_iff.mpr (by
    intro y inside
    obtain ⟨ε,ep,d,dp,grow⟩:=extend y
    exact ⟨d,dp,fun z near=>grow y (by simpa only [dist_self] using ep) inside z near⟩)
  have closed:IsClosed G:=isClosed_of_closure_subset (by
    intro z inCl
    obtain ⟨ε,ep,d,dp,grow⟩:=extend z
    obtain ⟨y,inside,near⟩:=Metric.mem_closure_iff.mp inCl (min ε d) (lt_min ep dp)
    exact grow y ((dist_comm y z).trans_lt (near.trans_le (min_le_left _ _))) inside z (near.trans_le (min_le_right _ _)))
  have full:G=univ:=(show IsClopen G from ⟨closed,opened⟩).eq_univ ⟨⟨x,same⟩,seed⟩
  exact fun y hy=>show (⟨y,hy⟩:P)∈G from full ▸ mem_univ _

theorem any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{n:E3}{h:ℝ}{x:E3}
    (g:HasCenteredOriginalFlatGerm s q b l n h x):
    ∃v:ℕ→s.carrier,Tendsto (fun i=>coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) (v i))) (l:Filter ℕ) (𝓝 x) := by
  obtain ⟨Q,u,inside,hit,_⟩:=g
  refine ⟨fun i=>Q.parameter i u,?_⟩
  rw [←hit]
  exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at inside)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_genuine_flat_germ_fills_its_entire_horizontal_level_if_original_chart_rims_are_uniform_locally
#print axioms TwoAxisHelicoid.Paper.any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point
