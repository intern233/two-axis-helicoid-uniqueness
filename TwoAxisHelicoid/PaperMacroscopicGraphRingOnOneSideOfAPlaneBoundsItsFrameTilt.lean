import TwoAxisHelicoid.PaperHorizontalProjectionInAGraphFrameIsContractive
import TwoAxisHelicoid.PaperOneSidedSlabBarrier
import TwoAxisHelicoid.CM1SpacerCorII31LogLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Matrix Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem one_sided_macroscopic_graph_ring_bounds_its_frame_tilt
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {r R:ℝ} (rp:0<r)(width:r<R)(turns:1≤n)(slope:0≤σ)
    (sub:almostFlatLogRegion r R G.α n ⊆ almostFlatLogRegion (ℓ/4) L G.α n)
    {m:E3}(unit:‖m‖=1){c:ℝ}
    (side:(∀w∈almostFlatLogRegion r R G.α n,c ≤ inner ℝ (a • coordinateToEuclidean (s.position (G.Ψ w))) m) ∨
      (∀w∈almostFlatLogRegion r R G.α n,inner ℝ (a • coordinateToEuclidean (s.position (G.Ψ w))) m≤c))
    {w₀:ℂ}(hw₀:w₀∈almostFlatLogRegion r R G.α n):
    ‖graphFrameHorizontal G.T m‖≤(|G.u w₀|+|inner ℝ (a • coordinateToEuclidean (s.position q)) m-c|)/R+
      σ*(1+2*Real.pi*n):=by
  let Z:=fun p:s.carrier=>a • s.position p-a • s.position q
  let J:=almostFlatLogRegion r R G.α n
  let M:=surfaceCartesianEquiv m
  let h:=inner ℝ (a • coordinateToEuclidean (s.position q)) m-c
  have narrow:AlmostFlatMultigraph Z (surfaceCurvatureScale (fun p=>a • s.position p)) G.T G.Ψ G.u r R G.α n σ:=
    ⟨G.graph.orthogonal,G.graph.continuous.mono sub,fun w hw=>G.graph.graph w (sub hw),fun w hw=>G.graph.smooth w (sub hw),
      fun w hw=>G.graph.minimal w (sub hw),fun w hw=>G.graph.gradient w (sub hw),fun w hw=>G.graph.curvature w (sub hw)⟩
  have mu:M ⬝ᵥ M=1:=by rw [←disk_cartesian_inner,surfaceEuclidean_toCartesian,real_inner_self_eq_norm_sq,unit];norm_num
  have identity(p:s.carrier):M ⬝ᵥ Z p+h=inner ℝ (a • coordinateToEuclidean (s.position p)) m-c:=by
    rw [dotProduct_comm,←disk_cartesian_inner];dsimp only [M,Z,h]
    rw [surfaceEuclidean_toCartesian,map_sub,map_smul,map_smul,inner_sub_left];ring
  have tilt:=graphFrameHorizontal_unit_sine G.T G.graph.orthogonal unit
  have Rpos:0≤R:=(rp.trans width).le
  have absTilt:Real.sqrt (1-(G.T.symm ![0,0,1] ⬝ᵥ M)^2)≤(|G.u w₀|+|h|)/R+σ*(1+2*Real.pi*n):=by
    rcases side with low|high
    · have above(w:ℂ)(hw:w∈J):0≤M ⬝ᵥ Z (G.Ψ w)+h:=by rw [identity];exact sub_nonneg.mpr (low w hw)
      have cap:=almostFlatMultigraph_halfspace_tilt_bound rp width turns slope narrow mu above hw₀
      exact cap.trans (add_le_add_left (div_le_div_of_nonneg_right (add_le_add_right (le_abs_self h) _) Rpos) _)
    · have below(w:ℂ)(hw:w∈J):0≤(-M) ⬝ᵥ Z (G.Ψ w)+(-h):=by
        rw [neg_dotProduct,←neg_add,identity];exact neg_nonneg.mpr (sub_nonpos.mpr (high w hw))
      have nm:(-M) ⬝ᵥ (-M)=1:=by rw [neg_dotProduct,dotProduct_neg,neg_neg,mu]
      have cap:=almostFlatMultigraph_halfspace_tilt_bound rp width turns slope narrow nm below hw₀
      rw [dotProduct_neg,neg_sq] at cap
      exact cap.trans (add_le_add_left (div_le_div_of_nonneg_right (add_le_add_right (neg_le_abs h) _) Rpos) _)
  exact tilt ▸ absTilt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_sided_macroscopic_graph_ring_bounds_its_frame_tilt
