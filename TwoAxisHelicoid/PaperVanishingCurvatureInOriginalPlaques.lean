import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
import TwoAxisHelicoid.PaperOriginalPatchNormalLimitAtEveryParameter
import TwoAxisHelicoid.PaperScaledPhysicalCurveNormalVariation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- On a physical ball of vanishing curvature, the limiting derivative
of an actual patch has one fixed unit normal throughout a parameter disk. -/
theorem ActualRegularLimitPatch.locally_constant_tangent_from_original_curvature_decay
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    (ap:∀i,0<a i)(fine:(l:Filter ℕ)≤atTop){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {R:ℝ}(rp:0<R)
    (flat:∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) x<R→surfaceCurvatureScale (fun w=>a i • s.position w) q<η):
    ∃m:E3,‖m‖=1 ∧ ∃d>0,d<1/4096 ∧ ∀z∈ball (0:ℂ) d,∀w:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ Q.position z w)) m=0:=by
  let X:=coordinateToEuclidean ∘ s.position
  let v:=fun i=>N (X (Q.parameter i 0))
  obtain ⟨m,un,cv⟩:=norm_one_field_ultrafilter_limit l v (fun i=>normal.unit _ (mem_range_self _))
  obtain ⟨d,K,dp,db,kp,paths⟩:=Q.original_radial_subpaths_in_ball rp
  refine ⟨m,un,d,dp,db,?_⟩
  intro z hz
  have conv:Tendsto (fun i=>N (X (Q.parameter i z))) (l:Filter ℕ) (𝓝 m):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let B:=ε/(2*K)
    have bp:0<B:=div_pos ep (by positivity)
    filter_upwards [paths,fine (flat B bp),(Metric.tendsto_nhds.mp cv) _ (half_pos ep)] with i hp hK near
    let γ:=fun t:ℝ=>Q.parameter i (t • z)
    have h:=original_scaled_curve_normal_variation s normal (ap i) (γ:=γ) bp.le (fun t ht=>(hp z hz t ht).2.1)
      (fun t ht=>(hK _ (hp z hz t ht).1).le) (fun t ht=>(hp z hz t ht).2.2)
    change ‖N (X (Q.parameter i ((1:ℝ) • z)))-N (X (Q.parameter i ((0:ℝ) • z)))‖≤B*K at h
    rw [one_smul,zero_smul,←dist_eq_norm] at h
    have eq:B*K=ε/2:=by dsimp [B];field_simp [kp.ne']
    rw [eq] at h
    have tri:=dist_triangle (N (X (Q.parameter i z))) (v i) m
    change dist (N (X (Q.parameter i 0))) m<ε/2 at near
    dsimp only [v] at tri
    linarith only [tri,h,near]
  intro w
  exact (actual_patch_normal_limit_at_every_parameter ap Q normal (ball_subset_ball db.le hz) un conv _).mp ⟨w,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.locally_constant_tangent_from_original_curvature_decay
