import TwoAxisHelicoid.PaperRegularPlanarParametrizationInverse
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The actual intrinsic manifold structure on a planar regular leaf admits the
ordinary affine parameter over every open part of its point-set plane. -/
theorem BlowdownRegularAtlas.affine_parameter_on_flat_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L \ S) {n:E3} (unit:‖n‖=1) (y:E3)
    (flat:∀p∈A.leaf x,inner ℝ p n=inner ℝ y n):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    let E:=normalReferencePlaneCoordinates unit
    let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
    ∀Ω:Set ℂ,IsOpen Ω→(∀w∈Ω,y+J w∈A.leaf x)→
      ∃F:ℂ→IntrinsicBlowdownLeaf A x,(∀z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
        ∀z∈Ω,(F z).position=y+J z:=by
  classical
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let E:=normalReferencePlaneCoordinates unit
  let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let P:E3→L[ℝ]ℂ:=E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (normalReferencePlane n).orthogonalProjectionOnto
  have pj(z:ℂ):P (J z)=z:=by
    change E.symm ((normalReferencePlane n).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  have jp(v:E3)(hv:inner ℝ v n=0):J (P v)=v:=by
    change (E (E.symm ((normalReferencePlane n).orthogonalProjectionOnto v)):E3)=_
    rw [E.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,hv,zero_smul,sub_zero]
  let G:=fun q:IntrinsicBlowdownLeaf A x=>P (q.position-y)
  have inverse(q:IntrinsicBlowdownLeaf A x):y+J (G q)=q.position:=by
    have h:inner ℝ (q.position-y) n=0:=by rw [inner_sub_left,flat _ q.mem_leaf,sub_self]
    exact (congrArg (y+·) (jp _ h)).trans (by abel)
  have one:Injective G:=fun q r eq=>IntrinsicBlowdownLeaf.ext (by rw [←inverse q,←inverse r,eq])
  dsimp only
  intro Ω op inside
  let F:=fun w:ℂ=>if h:w∈Ω then (⟨y+J w,inside w h⟩:IntrinsicBlowdownLeaf A x) else ⟨x,A.mem_leaf_self x⟩
  have pos(w:ℂ)(hw:w∈Ω):(F w).position=y+J w:=by simp [F,hw]
  refine ⟨F,?_,pos⟩
  intro z hz
  apply smooth_local_section_of_injective_regular_complex_coordinate one
  · filter_upwards [op.mem_nhds hz] with w hw
    change P ((F w).position-y)=w
    rw [pos w hw,add_sub_cancel_left,pj]
  let q:=F z
  let e:=chartAt ℂ q
  let b:=e q
  let D:=IntrinsicBlowdownLeaf.cartesian A ∘ e.symm
  let X:=fun w:ℂ=>(e.symm w).position
  have qb:q∈e.source:=mem_chart_source ℂ q
  obtain ⟨hd,di⟩:=(A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ q)).1 b (e.map_source qb)
  have coord:X=coordinateToEuclidean ∘ D:=funext (fun w=>(surfaceEuclidean_toCartesian _).symm)
  have sx:ContDiffAt ℝ ∞ X b:=coord ▸ coordinateToEuclidean.contDiff.contDiffAt.comp b hd
  have ix:Injective (fderiv ℝ X b):=by
    rw [coord,fderiv_comp b coordinateToEuclidean.differentiableAt (hd.differentiableAt (by simp)),coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp di
  let g:=G ∘ e.symm
  have sg:ContDiffAt ℝ ∞ g b:=P.contDiff.contDiffAt.comp b (sx.sub contDiffAt_const)
  refine ⟨sg,?_⟩
  have eq:X=fun w=>y+J (g w):=funext (fun w=>(inverse _).symm)
  have der:HasFDerivAt X (J.comp (fderiv ℝ g b)) b:=by
    rw [eq]
    exact (J.hasFDerivAt.comp b (sg.differentiableAt (by simp)).hasFDerivAt).const_add y
  intro u v same
  apply ix
  rw [der.fderiv]
  exact congrArg J same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.affine_parameter_on_flat_leaf
