import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem the_actual_spatial_distance_of_each_anchored_multigraph_mark_from_its_own_core_is_at_most_its_physical_radius_plus_the_sharp_anchored_height_bound
    {s:PaperSurface}{a:ℝ}{p:s.carrier}{ℓ L σ b:ℝ}{N:ℕ}(lp:0<ℓ)(room:ℓ<L)(sp:0≤σ):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    ∀G:OriginalAnchoredBlowupGraph X (fun v=>a • s.position v) p ℓ L N σ b,
    ∀w∈almostFlatLogRegion (ℓ/4) L G.α N,Real.log ℓ≤w.re →
      dist (X (G.Ψ w)) (X p) ≤ Real.exp w.re+3*ℓ+σ*(2*Real.pi*(N:ℝ)*ℓ+Real.exp w.re):=by
  intro X G w hw radial
  have phys(v:s.carrier):X v=coordinateToEuclidean (a • s.position v):=(map_smul _ _ _).symm
  have hi:=G.height_le_of_inner_anchor phys lp room sp hw radial
  have size:‖coordinateToEuclidean (logarithmicGraph G.u w)‖=dist (X (G.Ψ w)) (X p):=by
    rw [←G.graph.graph w hw,orthogonal_coord_norm_eq G.graph.orthogonal,phys,phys,dist_eq_norm,map_sub]
  have norm:=norm_coord_sq (logarithmicGraph G.u w)
  change ‖coordinateToEuclidean (logarithmicGraph G.u w)‖^2=(exp w).re^2+(exp w).im^2+(G.u w)^2 at norm
  have h:=complex_exp_norm_sq w
  rw [show 2*w.re=w.re+w.re by ring,Real.exp_add] at h
  rw [size] at norm
  have v:dist (X (G.Ψ w)) (X p)≤Real.exp w.re+|G.u w|:=by
    nlinarith only [norm,h,sq_abs (G.u w),mul_nonneg (Real.exp_pos w.re).le (abs_nonneg (G.u w)),dist_nonneg (x:=X (G.Ψ w)) (y:=X p),Real.exp_pos w.re,abs_nonneg (G.u w)]
  linarith only [v,hi]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_spatial_distance_of_each_anchored_multigraph_mark_from_its_own_core_is_at_most_its_physical_radius_plus_the_sharp_anchored_height_bound
