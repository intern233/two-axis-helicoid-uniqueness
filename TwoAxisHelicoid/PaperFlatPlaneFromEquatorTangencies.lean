import TwoAxisHelicoid.PaperHarmonicCriticalZeroFiber
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- If the atlas tangent plane is parallel to an affine plane at every
point on it, the height on each regular patch which meets that plane
vanishes identically after subtracting the plane height. -/
theorem BlowdownRegularAtlas.patch_height_constant_of_critical_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {m:E3}{c:ℝ}
    (ortho:∀y∈L\S,inner ℝ y m=c→∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0)
    {x:E3}(P:ActualRegularLimitPatch s a l L x){r:ℝ}(small:r≤1/4096)
    (reg:∀w∈ball (0:ℂ) r,coordinateToEuclidean (P.position w)∈L\S)
    {z:ℂ}(hz:z∈ball (0:ℂ) r)(meet:inner ℝ (coordinateToEuclidean (P.position z)) m=c):
    ∀w∈ball (0:ℂ) r,inner ℝ (coordinateToEuclidean (P.position w)) m=c:=by
  let T:=(innerSL ℝ m).comp coordinateToEuclidean
  let h(w:ℂ):=T (P.position w)-c
  have ht(w:ℂ):T (P.position w)=inner ℝ (coordinateToEuclidean (P.position w)) m:=by change inner ℝ m _=inner ℝ _ m;exact real_inner_comm _ _
  have sub:ball (0:ℂ) r⊆ball 0 (1/4096):=ball_subset_ball small
  have harm:HarmonicOnNhd h (ball 0 r):=fun w hw=>
    ((P.harmonic w (sub hw)).comp_CLM T).sub (harmonicAt_const c)
  have origin:h z=0:=by dsimp [h];rw [ht,meet,sub_self]
  have crit(w:ℂ)(hw:w∈ball (0:ℂ) r)(h0:h w=0):fderiv ℝ h w=0:=by
    have e:inner ℝ (coordinateToEuclidean (P.position w)) m=c:=(ht w).symm.trans (sub_eq_zero.mp h0)
    have dh:HasFDerivAt h (T.comp (fderiv ℝ P.position w)) w:=
      (T.hasFDerivAt.comp w (P.analytic w (sub hw)).differentiableAt.hasFDerivAt).sub_const c
    rw [dh.fderiv]
    ext v
    change inner ℝ m (coordinateToEuclidean (fderiv ℝ P.position w v))=0
    rw [real_inner_comm]
    apply ortho _ (reg w hw) e
    rw [←A.tangentPlane_eq_of_patch (reg w hw) P (sub hw) rfl]
    exact ⟨v,rfl⟩
  have all:=harmonic_zero_on_disk_of_only_critical_zeros harm hz origin crit
  intro w hw
  exact (ht w).symm.trans (sub_eq_zero.mp (all w hw))

/-- Pointwise equatorial tangent convergence, as produced by another
rescaling, suffices for the full flat-leaf predicate on the atlas. -/
theorem BlowdownRegularAtlas.flat_plane_of_equator_tangencies
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {m:E3}{c:ℝ}(unit:‖m‖=1)(set:{y:E3|inner ℝ y m=c}⊆L)
    (meet:∃y∈L\S,inner ℝ y m=c)
    (ortho:∀y∈L\S,inner ℝ y m=c→∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0):
    IsFlatBlowdownPlane A m c:=by
  have step {x y:E3}(e:A.directStep x y):inner ℝ x m=c ↔ inner ℝ y m=c:=by
    obtain ⟨hx,_,r,rp,sm,reg,z,hz,hit⟩:=e
    let P:=A.patches x hx
    have hp:coordinateToEuclidean (P.position 0)=x:=P.center
    have h0:(0:ℂ)∈ball 0 r:=mem_ball_self rp
    constructor
    · intro eq
      have all:=A.patch_height_constant_of_critical_plane ortho P sm reg h0 (by rw [hp];exact eq)
      exact (congrArg (fun v=>inner ℝ v m) hit).symm.trans (all z hz)
    · intro eq
      have all:=A.patch_height_constant_of_critical_plane ortho P sm reg hz (by rw [hit];exact eq)
      exact (congrArg (fun v=>inner ℝ v m) hp).symm.trans (all 0 h0)
  have leaf {x y:E3}(rel:y∈A.leaf x):inner ℝ x m=c ↔ inner ℝ y m=c:=by
    change Relation.EqvGen A.directStep x y at rel
    induction rel with
    | rel _ _ h => exact step h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ⟨unit,set,meet,fun x hx eq y hy v hv=>ortho y (A.leaf_subset_regular hx hy) ((leaf hy).mp eq) v hv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.patch_height_constant_of_critical_plane
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.flat_plane_of_equator_tangencies
