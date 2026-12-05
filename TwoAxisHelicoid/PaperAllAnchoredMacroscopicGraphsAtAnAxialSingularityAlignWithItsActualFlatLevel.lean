import TwoAxisHelicoid.PaperAnchoredGraphEntireMacroscopicAnnulusHasSmallHeight
import TwoAxisHelicoid.PaperCrossingOrOneSidednessControlsEveryAnchoredMacroscopicGraphFrame
import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Uniform macroscopic frame alignment for genuine anchored original graphs.
The known leaf is planar at every regular point of the fixed level. The putative
singularity at its center is excluded from the entire testing annulus. -/
theorem all_original_anchored_macroscopic_graphs_align_with_the_true_plane
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    (unique:∀x∈S,inner ℝ x m=c → x=z)
    {L σ:ℝ}(outer:0<L)(slope:0<σ)(small:σ≤1/2){n:ℕ}(turns:1≤n):
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀(q:s.carrier){ℓ b:ℝ},0<ℓ → ℓ<δ →
      dist (a i • coordinateToEuclidean (s.position q)) z≤δ →
      ∀G:OriginalAnchoredBlowupGraph (fun p=>a i • coordinateToEuclidean (s.position p))
        (fun p=>a i • s.position p) q ℓ L n σ b,
      ∀v:E3,inner ℝ v m=0 → |G.T (surfaceCartesianEquiv v) 2| ≤ (σ*(4+2*Real.pi*(n:ℝ)))*‖v‖:=by
  let R:=L/2
  let r:=R/2
  have rp:0<r:=half_pos (half_pos outer)
  have Rp:0<R:=half_pos outer
  have row:r<R:=half_lt_self Rp
  let K:= (closedBall z (3*R) ∩ (ball z (r/2))ᶜ) ∩ {x:E3|inner ℝ x m=c}
  have compact:IsCompact K:=((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have plane:∀x∈K,inner ℝ x m=c ∧ x∉S:=by
    intro x hx
    refine ⟨hx.2,fun sx=>hx.1.2 ?_⟩
    rw [unique x sx hx.2];exact mem_ball_self (half_pos rp)
  obtain ⟨U,_,into,control⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits outside flat compact plane slope
  obtain ⟨δ,δp,δr,δσ,rings⟩:=original_anchored_graph_outer_ring_estimates L σ n outer slope turns
  refine ⟨δ,δp,control.mono ?_⟩
  intro i fixed q ℓ b ep tiny near G v hv
  obtain ⟨sub,⟨w₀,seed⟩,all⟩:=rings s (a i) q ep tiny G
  let X:=fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)
  have height:|inner ℝ (X q) m-c|≤σ*R:=by
    rw [←level,←inner_sub_left]
    have d:=abs_real_inner_le_norm (X q-z) m
    rw [flat.1,mul_one] at d
    exact d.trans (show ‖X q-z‖≤σ*R from near.trans δσ)
  have localN(w:ℂ)(hw:w∈almostFlatLogRegion r R G.α n)(hit:inner ℝ (X (G.Ψ w)) m=c):
      let nx:=N (coordinateToEuclidean (s.position (G.Ψ w)))
      ‖nx-m‖≤σ ∨ ‖nx+m‖≤σ:=by
    obtain ⟨lo,hi,hh⟩:=all w hw
    have half:2*σ*R≤R:=by nlinarith only [mul_le_mul_of_nonneg_right small Rp.le]
    obtain ⟨left,right⟩:=original_graph_ring_in_fixed_physical_annulus G (sub hw) rp row.le lo hi (hh.trans half) (near.trans δr)
    have inK:X (G.Ψ w)∈K:=⟨⟨mem_closedBall.mpr right,fun hr=>not_lt_of_ge left (mem_ball.mp hr)⟩,hit⟩
    exact (fixed (G.Ψ w) (into inK)).imp le_of_lt le_of_lt
  have tilt:=original_macroscopic_graph_ring_has_small_tilt_from_normal_control_on_its_level normal (A.positive i) G rp row turns slope.le sub flat.1 localN seed
  have seedHeight:|G.u w₀|≤2*σ*R:=(all w₀ seed).2.2
  have cost: (|G.u w₀|+|inner ℝ (X q) m-c|)/R≤3*σ:=(div_le_iff₀ Rp).mpr (by nlinarith only [seedHeight,height])
  have pos:0≤2*Real.pi*(n:ℝ)*σ:=by positivity
  have cap:‖graphFrameHorizontal G.T m‖≤σ*(4+2*Real.pi*(n:ℝ)):=tilt.trans (max_le (by nlinarith only [pos,slope]) (by dsimp only [X] at cost;nlinarith only [cost]))
  exact (graph_frame_vertical_component_of_horizontal_vector G.T G.graph.orthogonal flat.1 v hv).trans
    (mul_le_mul_of_nonneg_right cap (norm_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_anchored_macroscopic_graphs_align_with_the_true_plane
