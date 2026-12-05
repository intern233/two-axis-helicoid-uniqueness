import TwoAxisHelicoid.PaperPatchAffineEquationContinues
import TwoAxisHelicoid.PaperARegularLeafOfConstantPhysicalHeightFillsItsCompleteAffinePlaneAcrossAnyCountableSingularSlice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- Transfer an affine equation from any actual marked patch to the canonical
intrinsic leaf, using compatibility of the analytic patch germs. -/
theorem BlowdownRegularAtlas.a_constant_height_subdisk_in_any_genuine_patch_pins_the_entire_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x m:E3}{σ d:ℝ}(reg:x∈L\S)(Q:ActualRegularLimitPatch s a l L x)(dp:0<d)
    (flat:∀z∈ball (0:ℂ) d,inner ℝ (coordinateToEuclidean (Q.position z)) m=σ):
    ∀y∈A.leaf x,inner ℝ y m=σ:=by
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
  have at0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have same:P.position 0=Q.position 0:=congrArg WithLp.ofLp (P.center.trans Q.center.symm)
  obtain ⟨U,V,uo,_,uz,_,_,vd,_,_,eq⟩:=P.compatible A.positive Q at0 at0 same (univ_mem (f:=𝓝 (0:ℂ))) (ball_mem_nhds 0 dp)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds uz)
  have dot(v:E3):m.ofLp ⬝ᵥ v.ofLp=inner ℝ v m:=(dotProduct_comm _ _).trans (coordinate_euclidean_inner v.ofLp m.ofLp).symm
  have entire:=A.leaf_affine_equation_of_actual_patch_disk reg p m.ofLp σ rp (fun w hw=>by
    obtain ⟨q,hq,meet⟩:P.position w∈Q.position '' V:=eq ▸ mem_image_of_mem _ (sub hw)
    change m.ofLp ⬝ᵥ P.position w=σ
    rw [←meet];exact (dot (coordinateToEuclidean (Q.position q))).trans (flat _ (vd hq)))
  exact fun y hy=>(dot y).symm.trans (entire y hy)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_constant_height_subdisk_in_any_genuine_patch_pins_the_entire_leaf
