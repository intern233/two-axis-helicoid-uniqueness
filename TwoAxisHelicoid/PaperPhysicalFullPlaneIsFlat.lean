import TwoAxisHelicoid.PaperNonzeroSingularPlanes
import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import TwoAxisHelicoid.PaperIsolatedAxesSecondarySingularCap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- A double leaf already identified as the complete punctured plane
with its full physical closure supplies the standard flat-plane predicate. -/
theorem BlowdownRegularAtlas.physical_full_plane_is_flat
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (closed:IsClosed L){x n:E3}{c:ℝ}(xr:x∈L \ S)(unit:‖n‖=1)
    (leaf:A.leaf x={z:E3|inner ℝ n z=c} \ S)
    (cl:closure (A.leaf x)={z:E3|inner ℝ n z=c}):
    IsFlatBlowdownPlane A n c:=by
  have loc(z:E3)(hz:z∈A.leaf x):inner ℝ n z=c:=((leaf ▸ hz):z∈{v:E3|inner ℝ n v=c}\ S).1
  refine ⟨unit,?_,⟨x,xr,(real_inner_comm _ _).trans (loc x (A.mem_leaf_self _))⟩,?_⟩
  · intro z h
    apply closure_minimal (fun q hq=>(A.leaf_subset_regular xr hq).1) closed
    rw [cl]
    exact (real_inner_comm _ _).trans h
  · intro y yr eqh z zy v tv
    have yx:y∈A.leaf x:=by rw [leaf];exact ⟨(real_inner_comm _ _).trans eqh,yr.2⟩
    have zx:z∈A.leaf x:=Relation.EqvGen.trans x y z yx zy
    have zr:=A.leaf_subset_regular xr zx
    let Q:=A.patches z zr
    obtain ⟨r,rp,_,_,inLeaf⟩:=A.leaf_contains_patch_nbhd xr zx Q
    have zero:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
    rw [←A.tangentPlane_eq_of_patch zr Q zero Q.center] at tv
    obtain ⟨t,rfl⟩:=tv
    let H: (Fin 3→ℝ)→L[ℝ]ℝ:=(innerSL ℝ n).comp coordinateToEuclidean
    have germ:H ∘ Q.position=ᶠ[𝓝 (0:ℂ)] (fun _=>c):=by
      filter_upwards [ball_mem_nhds (0:ℂ) rp] with u hu
      exact loc _ (inLeaf u hu).1
    have jet:=H.hasFDerivAt.comp 0 (Q.analytic _ zero).differentiableAt.hasFDerivAt
    have zjet:=jet.fderiv.symm.trans (germ.fderiv_eq.trans (fderiv_const_apply c))
    rw [real_inner_comm]
    exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D t) zjet
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_full_plane_is_flat

