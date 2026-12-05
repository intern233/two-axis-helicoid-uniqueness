import TwoAxisHelicoid.PaperMaterialComponentHeightCollapsePassesToRegularBlowdownPatches
import TwoAxisHelicoid.PaperPatchAffineEquationContinues
import TwoAxisHelicoid.PaperRadialLeafAffinePlane
import TwoAxisHelicoid.HarmonicLocalMaximum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold InnerProductSpace
open scoped Topology RealInnerProductSpace

set_option maxHeartbeats 50000 in
/-- The supporting-plane maximum principle also applies at height zero.
Every regular leaf which touches the closed positive halfspace has constant
height and all its tangents perpendicular to the prescribed normal. -/
theorem BlowdownRegularAtlas.horizontal_leaf_of_collapsed_nonnegative_height
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (fine:(l:Filter ℕ)≤atTop)(n:E3):
    let X:=coordinateToEuclidean ∘ s.position
    (∀B ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 B) p→
      |max (inner ℝ (Y q) n) 0-max (inner ℝ (Y p) n) 0|<ε)→
    ∀x∈L\S,0≤ inner ℝ x n→∀y∈A.leaf x,inner ℝ y n=inner ℝ x n ∧
      ∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) n=0:=by
  intro X collapse x xr high
  let Q:=A.patches x xr
  obtain ⟨d,dp,_,plate⟩:=Q.positive_height_is_constant_on_subdisk A.positive fine n collapse
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  let h:=T ∘ Q.position
  have ev(z:ℂ):h z=inner ℝ (coordinateToEuclidean (Q.position z)) n:=real_inner_comm (coordinateToEuclidean (Q.position z)) n
  have h0:h 0=inner ℝ x n:=by rw [ev,Q.center]
  have loc:IsLocalMax h 0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) dp] with z hz
    change h z≤h 0
    rw [h0,ev]
    exact (le_max_left _ 0).trans_eq ((plate z hz).trans (max_eq_left high))
  have harmonic:HarmonicAt h 0:=(Q.harmonic 0 (mem_ball_self (by norm_num))).comp_CLM T
  obtain ⟨b,bp,constant⟩:=Metric.mem_nhds_iff.mp (harmonic_eventually_constant_at_local_max harmonic loc)
  have dot(y:E3):inner ℝ n y=WithLp.ofLp n ⬝ᵥ WithLp.ofLp y:=by rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  have seed(z:ℂ)(hz:z∈ball 0 b):WithLp.ofLp n ⬝ᵥ Q.position z=inner ℝ n x:=by
    have h':h z=h 0:=constant hz
    change inner ℝ n (coordinateToEuclidean (Q.position z))=inner ℝ n (coordinateToEuclidean (Q.position 0)) at h'
    rw [Q.center,dot] at h';exact h'
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  have all:=A.leaf_affine_equation_of_actual_patch_disk xr p (WithLp.ofLp n) (inner ℝ n x) bp seed
  have sub:A.leaf x⊆{y:E3|innerSL ℝ n y=inner ℝ n x}:=fun y hy=>(dot y).trans (all y hy)
  have tang:=A.leaf_tangent_of_constant_height xr (innerSL ℝ n) sub
  intro y hy
  have eqy:inner ℝ n y=inner ℝ n x:=sub hy
  exact ⟨(real_inner_comm n y).trans (eqy.trans (real_inner_comm x n)),fun v hv=>(real_inner_comm n (coordinateToEuclidean v)).trans (tang y hy v hv)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.horizontal_leaf_of_collapsed_nonnegative_height
