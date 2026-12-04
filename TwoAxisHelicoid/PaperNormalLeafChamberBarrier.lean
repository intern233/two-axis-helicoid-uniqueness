import TwoAxisHelicoid.PaperRegularLeafChamberBarrier
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At a regular contact point of the supporting plane, sufficiently small
windows contain no connected subset of the complementary positive side
whose closure reaches the contact point. -/
theorem BlowdownRegularAtlas.one_sided_leaf_traps_each_connected_complement_near_regular_contact
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x p:E3} (reg:x∈L \ S) (ns:p∉S)
    (regular:∃ V∈𝓝 p,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (m:E3) (unit:‖m‖=1) (side:∀ y∈A.leaf x,0 < inner ℝ y m)
    (zero:inner ℝ p m=0) (contact:p∈closure (A.leaf x)) :
    ∃ U:Set E3,U∈𝓝 p ∧ ∀ K:Set E3,K⊆U → IsPreconnected K →
      (∀ y∈K,0 < inner ℝ y m) → Disjoint K (A.leaf x) → p∉closure K := by
  let E:=normalReferencePlaneCoordinates unit
  let P:E3→L[ℝ]ℂ:=E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (normalReferencePlane m).orthogonalProjectionOnto
  let T:=innerSL ℝ m
  have act(q:E3):T q=inner ℝ q m:=by change inner ℝ m q=inner ℝ q m;exact real_inner_comm _ _
  let base:C(ℂ,E3):=⟨fun z=>(E z:E3),continuous_subtype_val.comp E.continuous⟩
  have projected(q:E3):base (P q)=q-T q • m:=by
    change (E (E.symm ((normalReferencePlane m).orthogonalProjectionOnto q)):E3)=_
    rw [E.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,act]
  have heightDist(q:E3):dist q (base (P q))=|T q|:=by
    rw [dist_eq_norm,projected,sub_sub_cancel,norm_smul,Real.norm_eq_abs,unit,mul_one]
  have normBase(z:ℂ):‖base z‖=‖z‖:=E.norm_map z
  have split(q:E3):‖q‖≤‖P q‖+|T q|:=by
    have tri:=dist_triangle q (base (P q)) (0:E3)
    rw [dist_zero_right,dist_zero_right,heightDist,normBase,add_comm] at tri
    exact tri
  obtain ⟨U,op,pin,rule⟩:=A.low_leaf_seals_connected_complement_near_contact finer reg ns regular hits outside P T split
    (fun y hy=>by rw [act];exact side y hy) (by rw [act,zero]) contact
  exact ⟨U,op.mem_nhds pin,fun K sub con pos=>rule K sub con (fun y hy=>by rw [act];exact pos y hy)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_traps_each_connected_complement_near_regular_contact
