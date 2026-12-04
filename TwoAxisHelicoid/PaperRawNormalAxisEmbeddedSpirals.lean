import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.PaperStraightenedLeafWinding
import TwoAxisHelicoid.PaperLowLeafNormalPathLifts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology
open scoped RealInnerProductSpace Topology Manifold

/-- If either prescribed line is normal to a flat isolated-origin
blowdown plane, at every transverse radius the actual positive leaf
contains embedded arcs of arbitrarily many complete turns in every
positive height strip adjacent to that plane. -/
theorem raw_normal_original_axis_arbitrarily_long_embedded_spirals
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
    ∀ R : ℝ, 0<R → ∀ ε : ℝ, 0<ε → ∀ k : ℕ, 0<k →
      ∃ γ : C(unitInterval,E3), Injective γ ∧ ∀ t : unitInterval,
        γ t ∈ A.leaf m ∧ 0 < inner ℝ (γ t) m ∧ inner ℝ (γ t) m < ε ∧
        γ t - inner ℝ (γ t) m • m =
          ((normalReferencePlaneCoordinates flat.1)
            (R • orientationRay (((k:ℝ)*(t:ℝ):ℝ):OrientationCircle)) : E3) := by
  obtain ⟨X,emb,ran,_,ax⟩ := raw_normal_original_axis_global_plane_coordinates s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  rw [raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat] at ran
  obtain ⟨reg,_,side,_,_,_,full,_,_⟩ :=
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
  intro R rpos ε epos k kpos
  let θ : C(unitInterval,ℝ) := ⟨fun t=>(k:ℝ)*(t:ℝ),by fun_prop⟩
  let w : C(unitInterval,ℂ) := ⟨fun t=>R • orientationRay ((θ t:ℝ):OrientationCircle),
    by
      let π : ℝ → OrientationCircle := (↑)
      have q : Continuous (π ∘ θ) := (QuotientAddGroup.continuous_mk : Continuous π).comp θ.continuous
      exact (continuous_const : Continuous (fun _ : unitInterval => R)).smul (orientationRay_continuous.comp q)⟩
  let β := J.comp w
  have base(t:unitInterval):inner ℝ (β t) m=0 :=
    (normalReferencePlane_mem m _).mp (E (w t)).property
  have wr(t:unitInterval):w t ≠ 0:= smul_ne_zero rpos.ne' (orientationRay_ne_zero _)
  have av(t:unitInterval):β t ∉ S:=by
    intro singular
    have b : β t=0 := iso singular
    have z:=congrArg P b
    change P (J (w t))=P 0 at z
    exact wr t (by simpa [jp] using z)
  obtain ⟨h,hitsγ⟩ := A.one_sided_leaf_lifts_normal_to_every_support_plane_path finer reg regular hits outside
    m flat.1 (fun y hy => (side y hy).1) β base av (full (base 0)) ε epos
  let γ:C(unitInterval,E3):=⟨fun t=>β t+h t • m,by fun_prop⟩
  have mem(t:unitInterval):γ t ∈ A.leaf m := (hitsγ t).2.2
  have angle(t:unitInterval):P (γ t) = w t:=by
    change P (J (w t)+h t • m)=_
    rw [map_add,map_smul,pm,smul_zero,add_zero,jp]
  have height(t:unitInterval):inner ℝ (γ t) m=h t:=by
    change inner ℝ (β t+h t • m) m=_
    rw [inner_add_left,base,ht,zero_add]
  refine ⟨γ,?_,fun t => ⟨mem t,height t ▸ (hitsγ t).1,height t ▸ (hitsγ t).2.1,?_⟩⟩
  · intro t u eqγ
    let path:Path t u := ⟨⟨Set.Icc.convexComb t u,Set.Icc.continuous_convexComb t u⟩,by simp,by simp⟩
    have cp:=path.continuous
    have ends:(γ ∘ path) 0 = (γ ∘ path) 1:=by simpa using eqγ
    have e := straightened_leaf_closed_angle X emb m ax P P.continuous ker (γ ∘ path)
      (γ.continuous.comp cp) (fun v => ran ▸ mem (path v)) (fun v => angle (path v) ▸ wr (path v))
      ends (θ ∘ path) (θ.continuous.comp cp) (fun v => by
        change _ = planeOrientationDirection (P (γ (path v)))
        rw [angle]
        exact (planeOrientationDirection_scaled_ray rpos _).symm)
    have du : (k:ℝ)*(t:ℝ)=(k:ℝ)*(u:ℝ):=by simpa [θ] using e
    exact Subtype.ext ((mul_left_cancel₀ (by exact_mod_cast kpos.ne' : (k:ℝ)≠0)) du)
  · rw [←proj,angle]
    rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_arbitrarily_long_embedded_spirals
