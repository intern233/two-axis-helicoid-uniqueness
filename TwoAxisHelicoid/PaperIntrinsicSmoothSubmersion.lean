import TwoAxisHelicoid.PaperTransverseLeafProjection
import TwoAxisHelicoid.PaperQuadraticDecayGlobalTilt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A smooth ambient submersion transverse to the leaf is a local homeomorphism in the
intrinsic leaf topology, including at points of a many-sheeted leaf. -/
theorem BlowdownRegularAtlas.intrinsic_transverse_smooth_coordinate_locally_homeomorphic
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L \ S)
    (P:E3→ℂ) (U:Set (IntrinsicBlowdownLeaf A x))
    (sm:∀q∈U,ContDiffAt ℝ 1 P q.position)
    (kernel:∀q∈U,∀v∈A.tangentPlane q.position,fderiv ℝ P q.position (coordinateToEuclidean v)=0→v=0):
    letI:=A.intrinsicLeafTopology regular
    IsLocalHomeomorphOn (fun q:IntrinsicBlowdownLeaf A x=>P q.position) U:=by
  let _:=A.intrinsicLeafTopology regular
  apply IsLocalHomeomorphOn.mk
  intro q qu
  have reg:=A.leaf_subset_regular regular q.mem_leaf
  let Q:=A.patches q.position reg
  obtain ⟨e,r,rp,_,qs,zero,target,compatible⟩:=A.intrinsicLeaf_chart_at regular q
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  have base:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have dQ:HasFDerivAt Q.position (fderiv ℝ Q.position 0) 0:=(Q.analytic 0 base).differentiableAt.hasFDerivAt
  have center:Y 0=q.position:=by change coordinateToEuclidean (Q.position 0)=_; rw [Q.center]
  have sm0:ContDiffAt ℝ 1 P (Y 0):=center ▸ sm q qu
  let T:=(fderiv ℝ P q.position).comp (coordinateToEuclidean.comp (fderiv ℝ Q.position 0))
  have der:HasFDerivAt F T 0:=by
    have deriv:= (sm0.differentiableAt one_ne_zero).hasFDerivAt.comp 0 (coordinateToEuclidean.hasFDerivAt.comp 0 dQ)
    rw [center] at deriv;exact deriv
  have inj:Injective T:=by
    intro p₁ p₂ equal
    let u:=p₁-p₂
    have eq:T u=0:=by simp [u,map_sub,equal]
    apply sub_eq_zero.mp
    have member:fderiv ℝ Q.position 0 u∈A.tangentPlane q.position:=by
      rw [←A.tangentPlane_eq_of_patch reg Q base Q.center]
      exact ⟨u,rfl⟩
    apply Q.regular 0 base
    rw [map_zero]
    exact kernel q qu _ member eq
  let D:ℂ≃L[ℝ]ℂ:= (LinearEquiv.ofBijective T.toLinearMap
    ⟨inj,LinearMap.surjective_of_injective (f:=T.toLinearMap) inj⟩).toContinuousLinearEquiv
  have smooth:ContDiffAt ℝ 1 F 0:=sm0.comp 0
    (coordinateToEuclidean.contDiff.contDiffAt.comp 0 (Q.analytic 0 base).contDiffAt)
  have d:HasStrictFDerivAt F (D:ℂ→L[ℝ]ℂ) 0:=by
    change HasStrictFDerivAt F T 0
    rw [←der.fderiv]
    exact smooth.hasStrictFDerivAt one_ne_zero
  let f:=d.toOpenPartialHomeomorph F
  have within:0∈f.source:=d.mem_toOpenPartialHomeomorph_source
  refine ⟨e.trans f,⟨qs,by change e q∈f.source;rw [zero];exact within⟩,?_⟩
  intro p hp
  have chart:e p∈ball 0 r:=target ▸ e.map_source hp.1
  change P p.position= F (e p)
  change P p.position=P (coordinateToEuclidean (Q.position (e p)))
  rw [←compatible (e p) chart,e.left_inv hp.1]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.intrinsic_transverse_smooth_coordinate_locally_homeomorphic
