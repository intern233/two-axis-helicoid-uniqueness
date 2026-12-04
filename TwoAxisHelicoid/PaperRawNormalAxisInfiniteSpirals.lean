import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.PaperSpatialInfiniteTurns
import TwoAxisHelicoid.PaperLeafPrescribedNormalLifts
import TwoAxisHelicoid.PaperLowLeafNormalPathLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology
open scoped RealInnerProductSpace Topology Manifold

/-- If either prescribed line is normal to a flat isolated-origin
blowdown plane, at every transverse radius the actual positive leaf
contains a connected infinite spiral in every positive height strip.
Successive turns decrease and approach the support plane uniformly. -/
theorem raw_normal_original_axis_infinite_spirals_with_uniform_zero_limit
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0) :
    ∀ R:ℝ,0<R→∀ε:ℝ,0<ε→∃(b:Bool) (F:ℕ→C(unitInterval,ℝ)),
      (∀n,F (n+1) 0=F n 1) ∧ StrictAnti (fun n=>F n 0) ∧
      (∀n t,0<F n t ∧ F n t<ε ∧
        ((normalReferencePlaneCoordinates flat.1)
        (R • orientationRay (((chooseTraversal b t:unitInterval):ℝ):OrientationCircle)):E3)+F n t • m∈A.leaf m) ∧
      ∀e:ℝ,0<e→∀ᶠ n in atTop,∀t,F n t<e := by
  obtain ⟨X,emb,ran,_,ax⟩ := raw_normal_original_axis_global_plane_coordinates s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat] at ran
  obtain ⟨reg,_,side,_,_,_,full,closed,_⟩ :=
    isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf s horizontal vertical
      finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let E:=normalReferencePlaneCoordinates flat.1
  let P:E3→L[ℝ]ℂ:=E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (normalReferencePlane m).orthogonalProjectionOnto
  let J:C(ℂ,E3):=⟨fun z=>(E z:E3),continuous_subtype_val.comp E.continuous⟩
  have proj(q:E3):J (P q)=q-inner ℝ q m • m:=by
    change (E (E.symm ((normalReferencePlane m).orthogonalProjectionOnto q)):E3)=_
    rw [E.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply,projectedTangentVelocity]
  have jp(z:ℂ):P (J z)=z:=by
    change E.symm ((normalReferencePlane m).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  have j0:J 0=0:=by change ((E 0 : normalReferencePlane m):E3)=0; simp
  have ht(t:ℝ):inner ℝ (t • m) m=t:=by simp [real_inner_smul_left,flat.1]
  have ker(v:E3):P v=0 ↔ v∈range (fun t:ℝ => t • m):=by
    constructor
    · intro h
      have aux:=proj v
      rw [h,j0] at aux
      exact ⟨_,(sub_eq_zero.mp aux.symm).symm⟩
    · rintro ⟨t,rfl⟩
      have aux:=proj (t • m)
      rw [ht,sub_self,←j0] at aux
      simpa only [jp] using congrArg P aux
  have pm:P m=0 := (ker m).2 ⟨1,one_smul _ _⟩
  obtain ⟨G,cg,polar⟩:=cut_leaf_ambient_angle X emb m ax P P.continuous ker
  rw [ran] at cg polar
  intro R rpos
  let π : ℝ → OrientationCircle := (↑)
  let w : C(unitInterval,ℂ) := ⟨fun t=>R • orientationRay (((t:ℝ):OrientationCircle)),by
    have q : Continuous (π ∘ (Subtype.val:unitInterval→ℝ)) :=
      (QuotientAddGroup.continuous_mk : Continuous π).comp continuous_subtype_val
    exact (continuous_const : Continuous (fun _:unitInterval=>R)).smul (orientationRay_continuous.comp q)⟩
  let β := J.comp w
  have base(t:unitInterval):inner ℝ (β t) m=0 :=
    (normalReferencePlane_mem m _).mp (E (w t)).property
  have wr(t:unitInterval):w t≠0:=smul_ne_zero rpos.ne' (orientationRay_ne_zero _)
  have av(t:unitInterval):β t∉S:=by
    intro singular
    have eq:β t=0:=iso singular
    exact wr t ((jp (w t)).symm.trans ((congrArg P eq).trans (map_zero P)))
  have endeq : β 1=β 0:=by
    apply congrArg J
    change R • orientationRay ((1:ℝ):OrientationCircle)=R • orientationRay ((0:ℝ):OrientationCircle)
    have one:((1:ℝ):OrientationCircle)=0:=by simpa only [Int.cast_one] using orientationCircle_int_zero 1
    rw [one];rfl
  apply spatial_low_lifts_form_infinite_turns rpos β endeq P pm (fun t=>jp (w t)) G cg polar
  · intro u up hc
    apply closed _ hc
    rw [inner_add_left,base,ht,zero_add];exact up
  · exact A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside
      m flat.1 (fun y hy=>(side y hy).1) β base av (full (base 0))
  · intro b
    exact A.one_sided_leaf_lifts_normal_from_every_low_start finer reg regular hits outside
      m flat.1 (fun y hy=>(side y hy).1) (β.comp (chooseTraversal b))
      (fun t=>base (chooseTraversal b t)) (fun t=>av (chooseTraversal b t))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_infinite_spirals_with_uniform_zero_limit
