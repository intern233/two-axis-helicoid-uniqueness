import TwoAxisHelicoid.PaperOriginalCenteredEndDisksCarryTheirIntrinsicBlowupGraphsAtFixedOuterRadius
import TwoAxisHelicoid.PaperActualLogMultigraphAreaLower
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.OneSidedDiskRigidFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Metric Function InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold
/-- On the actual ambient logarithmic graph, every derivative of its parametrization
is perpendicular to the originally supplied geometric normal, in the graph frame. -/
theorem original_anchored_log_graph_normal_equations
    {s:PaperSurface}{M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    {w:ℂ}(hw:w∈almostFlatLogRegion (ℓ/4) L G.α n):
    let vN:=surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (G.Ψ w))))
    ∀v:ℂ,![(v*exp w).re,(v*exp w).im,fderiv ℝ G.u w v] ⬝ᵥ G.T vN=0:=by
  intro vN v
  let F:=logarithmicGraph G.u
  let B:=G.T.symm.toContinuousLinearMap
  let P:=fun z=>a⁻¹ • (B (F z)+a • s.position q)
  have pos(z:ℂ)(hz:z∈almostFlatLogRegion (ℓ/4) L G.α n):P z=s.position (G.Ψ z):=by
    have eq:=congrArg G.T.symm (G.graph.graph z hz)
    rw [G.T.symm_apply_apply] at eq
    have back:a • s.position (G.Ψ z)=B (F z)+a • s.position q:=sub_eq_iff_eq_add.mp eq
    dsimp only [P]
    rw [←back,inv_smul_smul₀ ap.ne']
  have field:(∀ᶠ z in 𝓝 w,(coordinateToEuclidean ∘ P) z∈M):=by
    filter_upwards [(isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hw] with z hz
    rw [Function.comp_apply,pos z hz,←hs]
    exact ⟨G.Ψ z,rfl⟩
  have diff:=(logarithmicGraph_contDiffAt (G.graph.smooth w hw)).differentiableAt (by simp)
  have dx:=coordinateToEuclidean.hasFDerivAt.comp w (((B.hasFDerivAt.comp w diff.hasFDerivAt).add_const (a • s.position q)).const_smul a⁻¹)
  have per:=normal.perpendicular (coordinateToEuclidean ∘ P) w _ dx field v
  change inner ℝ (coordinateToEuclidean (a⁻¹ • B (fderiv ℝ F w v))) (N (coordinateToEuclidean (P w)))=0 at per
  rw [pos w hw,map_smul,real_inner_smul_left] at per
  have unscaled:inner ℝ (coordinateToEuclidean (B (fderiv ℝ F w v))) (coordinateToEuclidean vN)=0:=
    (mul_eq_zero.mp per).resolve_left (inv_ne_zero ap.ne')
  rw [disk_cartesian_inner] at unscaled
  have e:=G.graph.orthogonal (B (fderiv ℝ F w v)) vN
  change G.T (G.T.symm (fderiv ℝ F w v)) ⬝ᵥ G.T vN=_ at e
  rw [G.T.apply_symm_apply,unscaled] at e
  change fderiv ℝ (logarithmicGraph G.u) w v ⬝ᵥ G.T vN=0 at e
  rwa [logarithmicGraph_fderiv ((G.graph.smooth w hw).differentiableAt (by simp)) v] at e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_anchored_log_graph_normal_equations
