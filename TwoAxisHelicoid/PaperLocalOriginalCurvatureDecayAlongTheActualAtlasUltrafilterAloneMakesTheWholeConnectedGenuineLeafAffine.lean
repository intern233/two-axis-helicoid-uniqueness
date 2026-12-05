import TwoAxisHelicoid.PaperRealRadialSubpathsOnOriginalLimitPlaques
import TwoAxisHelicoid.PaperOriginalPatchNormalLimitAtEveryParameter
import TwoAxisHelicoid.PaperScaledPhysicalCurveNormalVariation
import TwoAxisHelicoid.PaperVanishingCurvatureInOriginalPlaques
import TwoAxisHelicoid.PaperPatchAffineEquationContinues
import TwoAxisHelicoid.PaperRadialLeafAffinePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- On a physical ball of vanishing curvature, the limiting derivative
of an actual patch has one fixed unit normal throughout a parameter disk. -/
theorem ActualRegularLimitPatch.locally_constant_tangent_from_original_curvature_decay_along_the_same_ultrafilter
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {R:ℝ}(rp:0<R)
    (flat:∀η:ℝ,0<η→∀ᶠ i:ℕ in (l:Filter ℕ),∀q:s.carrier,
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
    filter_upwards [paths,flat B bp,(Metric.tendsto_nhds.mp cv) _ (half_pos ep)] with i hp hK near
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
/-- Vanishing original curvature on one spatial neighborhood pins every
point and tangent plane of the whole actual leaf to one affine plane. -/
theorem BlowdownRegularAtlas.affine_leaf_of_local_original_curvature_decay_along_the_same_ultrafilter
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {x:E3}(xr:x∈L \ S){R:ℝ}(rp:0<R)
    (flat:∀η:ℝ,0<η→∀ᶠ i:ℕ in (l:Filter ℕ),∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) x<R→surfaceCurvatureScale (fun w=>a i • s.position w) q<η):
    ∃m:E3,‖m‖=1 ∧ ∀y∈A.leaf x,∀w∈A.tangentPlane y,inner ℝ (coordinateToEuclidean w) m=0:=by
  let Q:=A.patches x xr
  obtain ⟨m,unit,d,dp,db,orth⟩:=Q.locally_constant_tangent_from_original_curvature_decay_along_the_same_ultrafilter A.positive normal rp flat
  let T:=(innerSL ℝ m).comp coordinateToEuclidean
  let f:=T ∘ Q.position
  have ev(y:Fin 3→ℝ):T y=inner ℝ m (coordinateToEuclidean y):=rfl
  have derv(z:ℂ)(hz:z∈ball 0 d):HasFDerivAt f (0:ℂ→L[ℝ]ℝ) z:=by
    have h:=T.hasFDerivAt.comp z ((Q.analytic z (ball_subset_ball db.le hz)).differentiableAt.hasFDerivAt)
    have zero:T.comp (fderiv ℝ Q.position z)=0:=by
      ext u
      change inner ℝ m (coordinateToEuclidean (fderiv ℝ Q.position z u))=0
      exact (real_inner_comm _ _).trans (orth z hz u)
    exact zero ▸ h
  have c(z:ℂ)(hz:z∈ball 0 d):f z=f 0:=isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:ℂ) d).isPreconnected
    (fun w hw=>(derv w hw).differentiableAt.differentiableWithinAt) (fun w hw=>(derv w hw).fderiv) hz (mem_ball_self dp)
  have dot(y:E3):inner ℝ m y=WithLp.ofLp m ⬝ᵥ WithLp.ofLp y:=by rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  have seed(z:ℂ)(hz:z∈ball 0 d):WithLp.ofLp m ⬝ᵥ Q.position z=inner ℝ m x:=by
    have h:=c z hz
    change T (Q.position z)=T (Q.position 0) at h
    rw [ev,ev,Q.center,dot] at h
    exact h
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  have all:=A.leaf_affine_equation_of_actual_patch_disk xr p (WithLp.ofLp m) (inner ℝ m x) dp seed
  have sub:A.leaf x⊆{y:E3|innerSL ℝ m y=inner ℝ m x}:=fun y hy=>(dot y).trans (all y hy)
  have tang:=A.leaf_tangent_of_constant_height xr (innerSL ℝ m) sub
  exact ⟨m,unit,fun y hy w hw=>(real_inner_comm _ _).trans (tang y hy w hw)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.affine_leaf_of_local_original_curvature_decay_along_the_same_ultrafilter
