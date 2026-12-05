import TwoAxisHelicoid.PaperAnyActualRescaledOriginalCMLogarithmicMultigraphRetainsTheSharpRadialAndAngularTrueIntrinsicTravelBudgetsDividedByItsPhysicalDilation
import TwoAxisHelicoid.PaperDyadicPhysicalPathConcatenation
import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
theorem all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation
    (s:PaperSurface){a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b:ℝ}{N:ℕ}(lp:0<ℓ)(room:ℓ<L)(small:σ^2≤1/4):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    ∀G:OriginalAnchoredBlowupGraph X (fun v=>a • s.position v) q ℓ L N σ b,∀w∈almostFlatLogRegion (ℓ/4) L G.α N,
      HasShortPhysicalPath X q (G.Ψ w) (2*((4*Real.pi*(N:ℝ)+2*Real.exp 1+4)*L+1)):=by
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  intro X G w hw
  let U:=almostFlatLogRegion (ℓ/4) L G.α N
  have op:IsOpen U:=(isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
  have gradient(z:ℂ)(hz:z∈U):fderiv ℝ G.u z 1 ^ 2+fderiv ℝ G.u z I ^ 2 ≤ Real.exp (2*z.re)/4:=(G.graph.gradient z hz).trans (by linarith only [mul_le_mul_of_nonneg_right small (Real.exp_pos (2*z.re)).le])
  obtain ⟨rad,circ⟩:=the_true_intrinsic_radial_and_circular_costs_on_a_genuine_dilated_original_multigraph_are_linear_in_its_physical_radius_and_arc_length_divided_by_its_dilation ap op G.graph.orthogonal G.graph.smooth gradient G.graph.graph
  obtain ⟨θ,θlo,θhi,start⟩:=G.inner_anchor
  let x:=Real.log ℓ
  let y:=w.re
  let b₀:ℂ:=⟨x,θ⟩
  let b₁:ℂ:=⟨x,w.im⟩
  have ident:(Real.log ℓ:ℂ)+(θ:ℂ)*I=b₀:=by apply Complex.ext <;> simp [b₀,x]
  rw [ident] at start
  have u0:Real.log (ℓ/4)<x:=Real.log_lt_log (by positivity) (by linarith only [lp])
  have xL:x<Real.log L:=Real.log_lt_log lp room
  have expx:Real.exp x=ℓ:=Real.exp_log lp
  have expy:Real.exp y<L:=(Real.exp_lt_exp.mpr hw.2.1).trans_eq (Real.exp_log (lp.trans room))
  let g:=s.physicalInducedMetric
  let A:=4*Real.pi*(N:ℝ)*L
  let B:=2*Real.exp 1*L
  have angle{t u:ℝ}(ab:t≤u)(tl:G.α<t)(uh:u<G.α+2*Real.pi*(N:ℝ)):
      riemannianEDistOf g (G.Ψ ⟨x,t⟩) (G.Ψ ⟨x,u⟩)≤ENNReal.ofReal (A/a):=by
    have v:=circ x t u ab (fun v hv=>⟨u0,xL,tl.trans_le hv.1,hv.2.trans_lt uh⟩)
    rw [expx] at v
    apply v.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right _ ap.le))
    dsimp only [A]
    have delta:u-t≤2*Real.pi*(N:ℝ):=by linarith only [tl,uh]
    nlinarith only [mul_le_mul_of_nonneg_left delta lp.le,mul_le_mul_of_nonneg_left room.le (show 0≤2*Real.pi*(N:ℝ) by positivity)]
  have circle:riemannianEDistOf g (G.Ψ b₀) (G.Ψ b₁)≤ENNReal.ofReal (A/a):=by
    rcases le_total θ w.im with le|le
    · exact angle le θlo hw.2.2.2
    · rw [riemannianEDistOf_comm];exact angle le hw.2.2.1 θhi
  have reach{t u:ℝ}(ab:t≤u)(tl:Real.log (ℓ/4)<t)(uh:u<Real.log L):
      riemannianEDistOf g (G.Ψ ⟨t,w.im⟩) (G.Ψ ⟨u,w.im⟩)≤ENNReal.ofReal (B/a):=by
    have v:=rad t u w.im ab (fun v hv=>⟨tl.trans_le hv.1,hv.2.trans_lt uh,hw.2.2⟩)
    apply v.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right _ ap.le))
    have ub:Real.exp u<L:=(Real.exp_lt_exp.mpr uh).trans_eq (Real.exp_log (lp.trans room))
    dsimp only [B];nlinarith only [mul_lt_mul_of_pos_left (show Real.exp u-Real.exp t<L by linarith only [ub,Real.exp_pos t]) (mul_pos (by norm_num:0<(2:ℝ)) (Real.exp_pos 1))]
  have ray:riemannianEDistOf g (G.Ψ b₁) (G.Ψ w)≤ENNReal.ofReal (B/a):=by
    rcases le_total x w.re with le|le
    · exact reach le u0 hw.2.1
    · rw [riemannianEDistOf_comm];exact reach le hw.1 xL
  have Lp:=lp.trans room
  have An:0≤A:=by dsimp only [A];positivity
  have Bn:0≤B:=by dsimp only [B];positivity
  let F:=(4*Real.pi*(N:ℝ)+2*Real.exp 1+4)*L+1
  have fpos:0<F:=by dsimp only [F];positivity
  have within:riemannianEDistOf g (G.Ψ b₀) (G.Ψ w)<ENNReal.ofReal (F/a):=by
    apply ((riemannianEDistOf_triangle g _ (G.Ψ b₁) _).trans (add_le_add circle ray)).trans_lt
    rw [←ENNReal.ofReal_add (div_nonneg An ap.le) (div_nonneg Bn ap.le),←add_div]
    apply ENNReal.ofReal_lt_ofReal_iff (div_pos fpos ap) |>.mpr
    apply div_lt_div_of_pos_right _ ap
    dsimp only [F,A,B];nlinarith only [lp.trans room]
  let X₀:=coordinateToEuclidean ∘ s.position
  have path:=has_short_physical_path_of_intrinsic_distance g X₀ s.physical_position_smooth_immersion.1 (fun _ _=>rfl) _ _ (div_pos fpos ap) within
  have scaled:HasShortPhysicalPath X (G.Ψ b₀) (G.Ψ w) (a*(F/a)):=HasShortPhysicalPath.of_dist_scale ap (fun v z=>by change dist (a • _) (a • _)=_;rw [dist_smul₀,Real.norm_of_nonneg ap.le];rfl) path
  rw [mul_div_cancel₀ _ ap.ne'] at scaled
  have fa:3*ℓ≤F:=by dsimp only [F];nlinarith only [room,mul_nonneg (show 0≤4*Real.pi*(N:ℝ)+2*Real.exp 1 by positivity) (lp.trans room).le,lp]
  exact (start.mono fa).trans_double scaled
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_points_of_a_genuine_anchored_original_small_slope_multigraph_are_reached_from_its_own_core_with_one_true_physical_path_budget_independent_of_its_inner_radius_and_physical_dilation
