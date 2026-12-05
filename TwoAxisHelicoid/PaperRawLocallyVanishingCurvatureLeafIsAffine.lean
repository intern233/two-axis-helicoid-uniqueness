import TwoAxisHelicoid.PaperVanishingCurvatureInOriginalPlaques
import TwoAxisHelicoid.PaperPatchAffineEquationContinues
import TwoAxisHelicoid.PaperRadialLeafAffinePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- Vanishing original curvature on one spatial neighborhood pins every
point and tangent plane of the whole actual leaf to one affine plane. -/
theorem BlowdownRegularAtlas.affine_leaf_of_local_original_curvature_decay
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (fine:(l:Filter ℕ)≤atTop){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {x:E3}(xr:x∈L \ S){R:ℝ}(rp:0<R)
    (flat:∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀q:s.carrier,
      dist (a i • coordinateToEuclidean (s.position q)) x<R→surfaceCurvatureScale (fun w=>a i • s.position w) q<η):
    ∃m:E3,‖m‖=1 ∧ ∀y∈A.leaf x,∀w∈A.tangentPlane y,inner ℝ (coordinateToEuclidean w) m=0:=by
  let Q:=A.patches x xr
  obtain ⟨m,unit,d,dp,db,orth⟩:=Q.locally_constant_tangent_from_original_curvature_decay A.positive fine normal rp flat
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
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.affine_leaf_of_local_original_curvature_decay
