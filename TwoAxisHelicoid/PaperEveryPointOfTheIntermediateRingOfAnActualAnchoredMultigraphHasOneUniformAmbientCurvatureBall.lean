import TwoAxisHelicoid.PaperAnyNearlyHorizontalIntermediateChordInAnAnchoredGraphFrameHasControlledCurvature
import TwoAxisHelicoid.PaperTheActualOuterRingLiesInAFixedPhysicalAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- On the testing annulus of a sufficiently flat macroscopic original
multigraph, a fixed-size ball controls every material sample, including
points from other material components. No restriction on the singular set
or on an orientation of its graph frame enters this estimate. -/
theorem every_test_ring_point_of_an_anchored_original_graph_controls_curvature_on_a_whole_material_ball :
    ∃η Q:ℝ,0<η ∧ η≤1/64 ∧ 0<Q ∧ ∀s:PaperSurface,∃B>0,∀a>0,∀q:s.carrier,
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let Y:=fun p:s.carrier=>a • s.position p
    ∀{ℓ L σ b:ℝ}{n:ℕ}(G:OriginalAnchoredBlowupGraph X Y q ℓ L n σ b){r:ℝ}
      (w:ℂ),w∈almostFlatLogRegion (ℓ/4) L G.α n → 2≤n → 0<ℓ → 0≤σ → σ≤η →
      0<r → 8*r<L → (4+2*Real.pi*(n:ℝ))*ℓ≤η*(r/2) →
      r≤dist (X (G.Ψ w)) (X q) → dist (X (G.Ψ w)) (X q)≤3*r →
      |G.u w|≤η*r/8 → a*B+4*(Q+1)*r≤‖X q‖ →
      ∀p:s.carrier,dist (X p) (X (G.Ψ w))<η*r/8 → surfaceCurvatureScale Y p≤2/(η*r):=by
  obtain ⟨η,Q,ep,es,qp,cone⟩:=any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature
  refine ⟨η,Q,ep,es,qp,?_⟩
  intro s
  obtain ⟨B,bp,ctl⟩:=cone s
  refine ⟨B,bp,?_⟩
  intro a ap q X Y ℓ L σ b n G r w hw turns lp sn ss rp large tiny lo hi shallow room p near
  let g:=G.Ψ w
  let d:=dist (X p) (X q)
  have er:η*r≤r:=by nlinarith only [mul_le_mul_of_nonneg_right es rp.le,rp]
  have dl:r/2≤d:=by
    change r/2≤dist (X p) (X q)
    linarith only [dist_triangle (X g) (X p) (X q),dist_comm (X g) (X p),lo,near,er,rp]
  have du:d<4*r:=by
    change dist (X p) (X q)<4*r
    linarith only [dist_triangle (X p) (X g) (X q),near,hi,er,rp]
  have phys(t:s.carrier):X t=coordinateToEuclidean (Y t):=(map_smul _ _ _).symm
  let v:=G.T (Y p-Y g)
  have vn:‖coordinateToEuclidean v‖=dist (X p) (X g):=by
    dsimp only [v]; rw [orthogonal_coord_norm_eq G.graph.orthogonal,phys,phys,dist_eq_norm,map_sub]
  have v2:|v 2|≤dist (X p) (X g):=by
    rw [←vn]
    apply abs_le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [norm_coord_sq v,sq_nonneg (v 0),sq_nonneg (v 1)]
  have id:G.T (Y p-Y q)=v+G.T (Y g-Y q):=by dsimp only [v];rw [←map_add,sub_add_sub_cancel]
  have angle:|G.T (Y p-Y q) 2|≤η*d:=by
    rw [id,Pi.add_apply,show G.T (Y g-Y q) 2=G.u w from congrFun (G.graph.graph w hw) 2]
    have bnd:=abs_add_le (v 2) (G.u w)
    have ed:=mul_le_mul_of_nonneg_left dl ep.le
    change dist (X p) (X g)<η*r/8 at near
    nlinarith only [bnd,v2,near,shallow,ed,mul_pos ep rp]
  have normCap:‖X q‖≤d+‖X p‖:=by
    simpa only [dist_zero_right,dist_comm (X q) (X p)] using dist_triangle (X q) (X p) 0
  have room':a*B+Q*d≤‖X p‖:=by
    nlinarith only [room,normCap,du,mul_le_mul_of_nonneg_left du.le qp.le]
  have out:=ctl a ap q p G turns lp sn ss ((half_pos rp).trans_le dl) (by linarith) (tiny.trans (mul_le_mul_of_nonneg_left dl ep.le)) angle room'
  apply (le_div_iff₀ (mul_pos ep rp)).mpr
  have mon:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dl ep.le) (surfaceCurvatureScale_nonnegative Y p)
  nlinarith only [out,mon]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_test_ring_point_of_an_anchored_original_graph_controls_curvature_on_a_whole_material_ball
