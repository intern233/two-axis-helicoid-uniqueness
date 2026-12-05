import TwoAxisHelicoid.PaperEachIntermediateHorizontalDirectionHasAFullMaterialLogWindow
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
import TwoAxisHelicoid.PaperHorizontalProjectionInAGraphFrameIsContractive
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The offset is any ambient vector. The material point acquired this way
also carries its full quarter-unit logarithmic chart. -/
theorem an_actual_anchored_original_graph_meets_the_horizontal_projection_of_every_intermediate_spatial_offset_with_explicit_vertical_error
    (s:PaperSurface){a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{N:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p))
      (fun p=>a • s.position p) q ℓ L N σ b)
    (lp:0<ℓ)(turns:2≤N)(sn:0≤σ)(v:E3)
    (innerRadius:ℓ≤‖graphFrameHorizontal G.T v‖)(outer:2*‖graphFrameHorizontal G.T v‖<L):
    ∃u:ℂ,Complex.exp u=graphFrameHorizontal G.T v ∧ u.re=Real.log ‖graphFrameHorizontal G.T v‖ ∧
      closedBall u (1/4)⊆almostFlatLogRegion (ℓ/4) L G.α N ∧
      dist (a • coordinateToEuclidean (s.position (G.Ψ u)))
        (a • coordinateToEuclidean (s.position q)+v) ≤
        3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+‖graphFrameHorizontal G.T v‖)+|G.T (surfaceCartesianEquiv v) 2| := by
  let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
  let Y:=fun p:s.carrier=>a • s.position p
  let V:=G.T (surfaceCartesianEquiv v)
  let r:=‖graphFrameHorizontal G.T v‖
  have rp:0<r:=lp.trans_le innerRadius
  obtain ⟨u,proj,re,window,_⟩:=every_intermediate_horizontal_point_has_an_interior_log_quarter_disk
    (α:=G.α) lp turns (graphFrameHorizontal G.T v) innerRadius outer
  have um:=window (mem_closedBall_self (by norm_num:(0:ℝ)≤1/4))
  have phys(p:s.carrier):X p=coordinateToEuclidean (Y p):=(map_smul _ _ _).symm
  have high:=G.height_le_of_inner_anchor phys lp (by linarith only [innerRadius,outer,rp]) sn um (re ▸ Real.log_le_log lp innerRadius)
  rw [re,Real.exp_log rp] at high
  refine ⟨u,proj,re,window,?_⟩
  have gap:‖coordinateToEuclidean (logarithmicGraph G.u u-V)‖=|G.u u-V 2|:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [norm_coord_sq,sq_abs]
    have realPart:(Complex.exp u).re=V 0:=congrArg Complex.re proj
    have imagPart:(Complex.exp u).im=V 1:=congrArg Complex.im proj
    change ((Complex.exp u).re-V 0)^2+((Complex.exp u).im-V 1)^2+(G.u u-V 2)^2=(G.u u-V 2)^2
    rw [realPart,imagPart];ring
  change dist (X (G.Ψ u)) (X q+v)≤_
  rw [dist_eq_norm,←sub_sub,phys,phys,←map_sub,←surfaceEuclidean_toCartesian v,←map_sub,
    ←orthogonal_coord_norm_eq G.graph.orthogonal,map_sub,G.graph.graph u um,gap]
  rw [surfaceEuclidean_toCartesian]
  exact (abs_sub _ _).trans (add_le_add high le_rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_anchored_original_graph_meets_the_horizontal_projection_of_every_intermediate_spatial_offset_with_explicit_vertical_error
