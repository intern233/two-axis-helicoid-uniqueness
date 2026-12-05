import TwoAxisHelicoid.PaperTrueAxialInvolutionOnIntrinsicHeightSection
import TwoAxisHelicoid.PaperNonfillableAxialGapLeafHasDiskAndConormal
import TwoAxisHelicoid.PaperTrueAxialDiskConjugateHeightIsOdd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- On the actual intrinsic height component through the true axis, the
given filled-leaf conjugate primitive reverses exactly after centering
at its axial point, for every choice of the filled primitive. -/
theorem raw_axial_section_reflects_the_given_filled_conjugate_and_normal
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {CS:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N CS)
    (no:letI:=CS
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {x:E3}(xr:x∈L\S){t:ℝ}(axial:t • m∈A.leaf x):
    letI:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀h:FilledLeafExactConormal (A.leaf x) S,∀p:(fun q:RemovableLeafPoint (A.leaf x) S=>inner ℝ q.position m) ⁻¹' {t},
      p.val.position=t • m→
      let K:=connectedComponent p
      let v:=fun q:K=>surfaceCartesianEquiv m ⬝ᵥ h.primitive q.val.val
      ∃e:K ≃ₜ K,Involutive e ∧ ∀q:K,
        (e q).val.val.position=trueMaterialAxisHalfTurn m q.val.val.position ∧
        h.normal (e q).val.val= -trueMaterialAxisHalfTurn m (h.normal q.val.val) ∧
        v (e q)+v q=2*(surfaceCartesianEquiv m ⬝ᵥ h.primitive p.val):=by
  let D:=A.leaf x
  let _:=(A.removableLeafChartCore finer regular xr).toTopologicalSpace
  let H:=trueMaterialAxisHalfTurn m
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have gap:t • m∉S:=(A.leaf_subset_regular xr axial).2
  have same:A.leaf (t • m)=D:=(A.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (A.mem_leaf_self _) axial
  obtain ⟨_,inv,single,_,_⟩:=raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf gap
  obtain ⟨_,near,_,W,onto,geom⟩:=raw_nonfillable_axial_gap_leaf_has_disk_and_physical_primitive s horizontal vertical
    finer shrinks A blowup regular hits outside hs normal hS no axis fp conf gap
  rw [same] at inv single near onto
  have miss(y:E3)(ys:y∈S):inner ℝ y m≠t:=by
    intro ht
    exact gap (((conf y ys).1.trans (congrArg (fun v:ℝ=>v • m) ht)) ▸ ys)
  intro h p hp K v
  obtain ⟨R,fit⟩:=A.every_filled_primitive_restricts_to_physical_single_leaf finer regular hits xr _ nc un orth single h
  obtain ⟨e,sq,act⟩:=A.intrinsic_axial_level_component_carries_true_involution finer regular hits xr _ nc un orth single axis inv miss p hp
  have odd:=(true_axial_disk_has_odd_centered_conjugate_height axis R inv near W onto geom).1
  have onD(w:(fun q:RemovableLeafPoint D S=>inner ℝ q.position m) ⁻¹' {t}):w.val.position∈D:=
    w.val.lies.elim id (fun ss=>(miss _ ss.1 w.property).elim)
  have dot(z:RawSpatialCoordinates):inner ℝ (coordinateToEuclidean z) m=surfaceCartesianEquiv m ⬝ᵥ z:=by
    rw [real_inner_comm m];exact disk_cartesian_inner _ _
  refine ⟨e,sq,?_⟩
  intro q
  obtain ⟨nq,vq⟩:=fit q.val.val (onD q.val)
  obtain ⟨nr,vr⟩:=fit (e q).val.val (onD (e q).val)
  obtain ⟨_,vp⟩:=fit p.val (onD p)
  obtain ⟨normals,values⟩:=odd q.val.val.position (onD q.val)
  refine ⟨act q,?_,?_⟩
  · rw [←nr,act,←nq];exact normals
  · change inner ℝ (coordinateToEuclidean (R.primitive (H q.val.val.position))) m-inner ℝ (coordinateToEuclidean (R.primitive (t • m))) m=
      -(inner ℝ (coordinateToEuclidean (R.primitive q.val.val.position)) m-inner ℝ (coordinateToEuclidean (R.primitive (t • m))) m) at values
    rw [←act,←hp,vr,vq,vp,dot,dot,dot] at values
    change surfaceCartesianEquiv m ⬝ᵥ h.primitive (e q).val.val+surfaceCartesianEquiv m ⬝ᵥ h.primitive q.val.val=_
    linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_axial_section_reflects_the_given_filled_conjugate_and_normal
