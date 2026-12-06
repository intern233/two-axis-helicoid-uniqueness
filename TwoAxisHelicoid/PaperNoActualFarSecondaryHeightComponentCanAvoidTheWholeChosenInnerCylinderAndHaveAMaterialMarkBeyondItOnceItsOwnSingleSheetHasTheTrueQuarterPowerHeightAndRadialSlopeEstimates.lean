import TwoAxisHelicoid.PaperEveryPrescribedPhysicalFarHeightComponentWithAContinuousOriginalHeightAndABoundedLocalProjectionCylinderUpperWallGivesActualZeroCollarsForAnyOfItsSingleValuedLogarithmicHeightSections
import TwoAxisHelicoid.PaperAnySingleSheetCartesianMinimalGraphAboveASecondaryPhysicalSuperlevelComponentMissingAPointOnEveryLargeCircleAndOneEntireInnerCircleIsNonpositiveIfItsTrueHeightAndRadialSlopeGrowAtMostAsTheFourthRoot
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology RealInnerProductSpace ContDiff

/-- This consumes the same chosen genuine original component, including
the actual material height, its real elliptic equation, a missing fiber
on each circle and the quarter-power pointwise estimates. It rules out
the component itself as soon as it misses the prescribed inner cylinder. -/
theorem a_true_far_original_positive_height_component_cannot_miss_an_entire_inner_physical_cylinder_and_contain_a_mark_beyond_it_under_the_actual_single_sheet_quarter_power_estimates
    (s:PaperSurface){m:E3}(mu:‖m‖=1)(c T R K:ℝ)(Tp:0<T)(gap:T<R)(kp:0≤K):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let H:=fun q:s.carrier=>inner ℝ (X q) m
    ∀p:s.carrier,c<H p → R<‖P p‖ →
    let C:=connectedComponentIn {q:s.carrier|c<H q ∧ T<‖P q‖} p
    let f:=fun q:C=>P q.val
    IsOpenEmbedding f →
    (∀r>T,∃θ:OrientationCircle,r • orientationRay θ∉range f) →
    (∀q:C,‖f q‖≠R) →
    (∀z:ℂ,T<‖z‖ → ∃B:ℝ,∀q∈C,dist (P q) z<1 → H q≤B) →
    ∀u:ℂ→ℝ,(∀q:C,u (f q)=H q.val-c) →
    (∀q:C,AnalyticAt ℝ u (f q) ∧ MinimalGraphEquation u (f q) ∧ ‖utsMgGrad u (f q)‖≤1/2) →
    (∀z:ℂ,exp z∈range f → R≤‖exp z‖ → |u (exp z)|≤K*Real.exp (z.re/4) ∧ |fderiv ℝ (u ∘ exp) z 1|≤K*Real.exp (z.re/4)) →
    False:=by
  intro X P H p above far C f emb cuts miss caps u data graph bounds
  have pC:p∈C:=mem_connectedComponentIn (show p∈{q:s.carrier|c<H q ∧ T<‖P q‖} from ⟨above,gap.trans far⟩)
  let B:=range f
  have eq:B=P '' C:=by ext w;constructor <;> rintro ⟨q,hit⟩;exact ⟨q.val,q.property,hit⟩;rcases hit with ⟨qc,qw⟩;exact ⟨⟨q,qc⟩,qw⟩
  have wall(b:ℝ)(bp:0<b)(z:ℂ)(remote:T<‖exp z‖)(absent:exp z∉B):∀ᶠ w in 𝓝 z,exp w∈B → u (exp w)≤b:=by
    let h:=fun v:ℂ=>u (exp v)+c
    have measured(v:ℂ)(q:s.carrier)(qc:q∈C)(val:P q=exp v):h v=H q:=by
      change u (exp v)+c=H q
      rw [←val,show u (P q)=H q-c from data ⟨q,qc⟩,sub_add_cancel]
    have actual:=on_every_prescribed_far_component_of_an_actual_original_height_superlevel_every_single_valued_section_in_the_true_logarithmic_projection_has_a_zero_collar_at_its_missing_fibers s mu c T (c+b) (by linarith only [bp]) p above (gap.trans far) caps h measured z remote (show exp z∉P '' C from eq ▸ absent)
    filter_upwards [actual] with w near owned
    have e:h w≤c+b:=near (show exp w∈P '' C from eq ▸ owned)
    dsimp only [h] at e;linarith only [e]
  have cg(z:ℂ)(zin:z∈B):AnalyticAt ℝ u z ∧ MinimalGraphEquation u z ∧ ‖utsMgGrad u z‖≤1/2:=by rcases zin with ⟨q,rfl⟩;exact graph q
  have cut(r:ℝ)(rR:R≤r):∃w:ℂ,‖w‖=r ∧ w∉B:=by
    obtain ⟨θ,missing⟩:=cuts r (gap.trans_le rR)
    refine ⟨r • orientationRay θ,?_,missing⟩
    rw [norm_smul,Real.norm_of_nonneg ((Tp.trans (gap.trans_le rR)).le),orientationRay_norm,mul_one]
  have emptyRing(z:ℂ)(size:‖z‖=R):z∉B:=by rintro ⟨q,rfl⟩;exact miss q size
  have nonpos:=an_actual_cartesian_minimal_graph_of_small_physical_slope_with_a_missing_point_on_each_exterior_circle_and_an_entire_missing_inner_circle_cannot_have_positive_height_beyond_that_circle_under_quarter_power_bounds emb.isOpen_range u Tp gap kp cg wall cut emptyRing bounds (P p) ⟨⟨p,pC⟩,rfl⟩ far
  have val:u (P p)=H p-c:=data ⟨p,pC⟩
  linarith only [nonpos,val,above]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_far_original_positive_height_component_cannot_miss_an_entire_inner_physical_cylinder_and_contain_a_mark_beyond_it_under_the_actual_single_sheet_quarter_power_estimates
