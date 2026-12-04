import TwoAxisHelicoid.PaperLeafPrescribedPlanarLifts
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every sufficiently low prescribed point in the initial normal fiber
lifts the whole regular path on its leaf, with uniform height growth. -/
theorem BlowdownRegularAtlas.one_sided_leaf_lifts_normal_from_every_low_start
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3) (unit:‖m‖=1) (side:∀ y∈A.leaf x,0 < inner ℝ y m) (β:C(unitInterval,E3))
    (plane:∀ t,inner ℝ (β t) m=0) (avoids:∀ t,β t∉S) :
    ∃ C δ:ℝ,1≤C ∧ 0<δ ∧ ∀ u:ℝ,β 0+u • m∈A.leaf x → C*u<δ →
      ∃ h:C(unitInterval,ℝ),h 0=u ∧ ∀ t,0<h t ∧ h t≤C*u ∧ β t+h t • m∈A.leaf x := by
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
  let B:C(unitInterval,ℂ):=⟨P ∘ β,P.continuous.comp β.continuous⟩
  have fixed(t:unitInterval):base (B t)=β t:=by
    change base (P (β t))=_
    rw [projected,act,plane,zero_smul,sub_zero]
  obtain ⟨C,δ,one,dp,lift⟩:=A.exact_lifts_from_every_low_point_of_support_plane_paths finer reg regular hits outside
    P T base split (fun q=>(heightDist q).le) (fun y hy=>by rw [act];exact side y hy) B (fun t=>by rw [fixed];exact avoids t)
  refine ⟨C,δ,one,dp,?_⟩
  intro u member low
  let y:=β 0+u • m
  have tm:T m=1:=by rw [act,real_inner_self_eq_norm_sq,unit];norm_num
  have ty:T y=u:=by dsimp [y];rw [map_add,map_smul,act,plane,tm];simp
  have pp:P m=0:=by
    change E.symm ((normalReferencePlane m).orthogonalProjectionOnto m)=0
    have val:((normalReferencePlane m).orthogonalProjectionOnto m:E3)=0:=by
      rw [normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,real_inner_self_eq_norm_sq,unit];simp
    rw [show (normalReferencePlane m).orthogonalProjectionOnto m=0 from Subtype.ext val,map_zero]
  have py:P y=B 0:=by dsimp [y,B];rw [map_add,map_smul,pp,smul_zero,add_zero]
  obtain ⟨γ,g0,curve⟩:=lift y member py (ty.symm ▸ low)
  refine ⟨⟨T ∘ γ,T.continuous.comp γ.continuous⟩,?_,?_⟩
  · change T (γ 0)=u
    rw [g0,ty]
  intro t
  obtain ⟨gy,pg,low⟩:=curve t
  have eq:=projected (γ t)
  rw [pg,fixed] at eq
  refine ⟨?_,ty ▸ low,?_⟩
  · change 0<T (γ t)
    rw [act];exact side _ gy
  · change β t+T (γ t) • m∈A.leaf x
    rw [eq,sub_add_cancel]
    exact gy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_lifts_normal_from_every_low_start
