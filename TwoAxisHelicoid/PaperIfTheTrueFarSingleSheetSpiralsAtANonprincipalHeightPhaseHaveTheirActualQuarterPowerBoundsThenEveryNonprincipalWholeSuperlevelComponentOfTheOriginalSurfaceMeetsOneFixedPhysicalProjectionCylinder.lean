import TwoAxisHelicoid.PaperNoActualFarSecondaryHeightComponentCanAvoidTheWholeChosenInnerCylinderAndHaveAMaterialMarkBeyondItOnceItsOwnSingleSheetHasTheTrueQuarterPowerHeightAndRadialSlopeEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology RealInnerProductSpace
theorem true_quarter_power_height_and_radial_slope_growth_on_the_actual_far_projected_pieces_of_one_height_phase_force_each_whole_nonprincipal_superlevel_component_to_meet_a_common_finite_physical_cylinder
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(c:ℝ)(o:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H(q:s.carrier):=inner ℝ (X q) m
    let V:={q:s.carrier|c<H q}
    (∀ε>0,∃B>0,∀q:s.carrier,B≤‖P q‖ → c<H q → q∉connectedComponentIn V o → |H q|<ε*‖P q‖) →
    (∃r>0,∀T≥r,∀p:s.carrier,c<H p → T<‖P p‖ → p∉connectedComponentIn V o →
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖P q‖} p
    let f:=fun q:C=>P q.val
    IsOpenEmbedding f ∧ (∀t>T,∃θ:OrientationCircle,t • orientationRay θ∉range f) ∧
      ∃u:ℂ→ℝ,(∀q:C,u (f q)=H q.val-c) ∧ (∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧ ‖utsMgGrad u (f q)‖≤1/2) ∧
      ∃K≥0,∀z:ℂ,exp z∈range f → |u (exp z)|≤K*Real.exp (z.re/4) ∧ |fderiv ℝ (u ∘ exp) z 1|≤K*Real.exp (z.re/4)) →
    ∃R>0,∀p:s.carrier,c<H p → p∉connectedComponentIn V o → ∃q∈connectedComponentIn V p,‖P q‖≤R:=by
  classical
  intro X P H V thin pieces
  obtain ⟨B,bp,small⟩:=thin 1 zero_lt_one
  obtain ⟨r,rp,get⟩:=pieces
  let T:=max r B
  let R:=T+1
  have tr:r≤T:=le_max_left .. 
  have bt:B≤T:=le_max_right .. 
  have Tp:0<T:=rp.trans_le tr
  have gap:T<R:=by dsimp [R];linarith
  refine ⟨R,Tp.trans gap,?_⟩
  intro p high secondary
  by_contra! fail
  have pf:R<‖P p‖:=fail p (mem_connectedComponentIn (show p∈V from high))
  let U:={q:s.carrier|c<H q ∧ T<‖P q‖}
  let C:=connectedComponentIn U p
  let f:=fun q:C=>P q.val
  obtain ⟨emb,cuts,u,meas,graph,K,kp,bound⟩:=get T tr p high (gap.trans pf) secondary
  have full(q:s.carrier)(qc:q∈C):q∈connectedComponentIn V p:=connectedComponentIn_mono p (show U⊆V from fun _ h=>h.1) qc
  have thinC(q:s.carrier)(qc:q∈C):|H q|<‖P q‖:=by
    have qu:=connectedComponentIn_subset U p qc
    have absent:q∉connectedComponentIn V o:=by
      intro oq
      have cc:connectedComponentIn V o=connectedComponentIn V p:=(connectedComponentIn_eq oq).trans (connectedComponentIn_eq (full q qc)).symm
      exact secondary (cc ▸ mem_connectedComponentIn (show p∈V from high))
    simpa only [one_mul] using small q (bt.trans qu.2.le) qu.1 absent
  have caps(z:ℂ)(_far:T<‖z‖):∃B':ℝ,∀q∈C,dist (P q) z<1 → H q≤B':=by
    refine ⟨‖z‖+1,?_⟩
    intro q qc close
    have n:‖P q‖≤dist (P q) z+‖z‖:=by simpa only [dist_zero_right] using dist_triangle (P q) z 0
    exact (le_abs_self _).trans ((thinC q qc).le.trans (by linarith only [n,close]))
  exact a_true_far_original_positive_height_component_cannot_miss_an_entire_inner_physical_cylinder_and_contain_a_mark_beyond_it_under_the_actual_single_sheet_quarter_power_estimates s mu c T R K Tp gap kp p high pf emb cuts (fun q=>(fail q.val (full q.val q.property)).ne') caps u meas graph (fun z owned _=>bound z owned)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_quarter_power_height_and_radial_slope_growth_on_the_actual_far_projected_pieces_of_one_height_phase_force_each_whole_nonprincipal_superlevel_component_to_meet_a_common_finite_physical_cylinder
