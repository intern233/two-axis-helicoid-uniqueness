import TwoAxisHelicoid.PaperUniformCurvatureFromEverySubsequence
import TwoAxisHelicoid.PaperOneDeepMaterialComponentExcludesSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
theorem one_deep_component_mark_controls_all_nearby_original_curvature
    (s:PaperSurface) (core:s.carrier) (R d:ℕ→ℝ) (p:ℕ→s.carrier)
    (dp:∀i,0<d i) (rp:∀i,0<R i) (grow:Tendsto R atTop atTop) (high:Tendsto d atTop atTop)
    (ratio:Tendsto (fun i=>d i/R i) atTop (𝓝 0))
    (miss:∀i,p i∉connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 (R i)) core)
    (x:E3) (xn:x≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>(d i)⁻¹ • X q
    (∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∃q∈connectedComponentIn (X ⁻¹' ball 0 (R i)) (p i),dist (Y i q) x<η)→
    ∃δ>0,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,dist (Y i q) x<δ→surfaceCurvatureScale (fun w=>(d i)⁻¹ • s.position w) q≤B:=by
  intro X Y marks
  apply uniform_local_bound_of_no_subsequence_blowup
  intro f fi
  apply deep_marked_component_excludes_original_singular_blowup s core (R ∘ f) (d ∘ f) (p ∘ f)
      (fun i=>dp _) (fun i=>rp _) (grow.comp fi) (high.comp fi) (ratio.comp fi) (fun i=>miss _) x xn
  exact fun η h=>fi.eventually (marks η h)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_deep_component_mark_controls_all_nearby_original_curvature
