import TwoAxisHelicoid.PaperLowLeafPlanePathLifts
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every compact physical path on the support plane, avoiding the singular
set and starting in the closure of a one-sided leaf, has an actual normal
lift in that same leaf with arbitrarily small positive height. -/
theorem BlowdownRegularAtlas.one_sided_leaf_lifts_normal_to_every_support_plane_path
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3) (unit:‖m‖=1) (side:∀ y∈A.leaf x,0 < inner ℝ y m) (β:C(unitInterval,E3))
    (plane:∀ t,inner ℝ (β t) m=0) (avoids:∀ t,β t∉S) (contact:β 0∈closure (A.leaf x)) :
    ∀ ε:ℝ,0<ε → ∃ h:C(unitInterval,ℝ),∀ t,0<h t ∧ h t<ε ∧ β t+h t • m∈A.leaf x := by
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
  have baseP(z:ℂ):P (base z)=z:=by
    change E.symm ((normalReferencePlane m).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  have baseT(z:ℂ):T (base z)=0:=by rw [act]; exact (normalReferencePlane_mem m _).mp (E z).property
  let B:C(unitInterval,ℂ):=⟨P ∘ β,P.continuous.comp β.continuous⟩
  have fixed(t:unitInterval):base (B t)=β t:=by
    change base (P (β t))=_
    rw [projected,act,plane,zero_smul,sub_zero]
  intro ε ep
  obtain ⟨γ,curve⟩:=A.arbitrarily_low_exact_lifts_of_support_plane_paths finer reg regular hits outside P T base split
    (fun q=>(heightDist q).le) baseP baseT (fun y hy=>by rw [act];exact side y hy) B
    (fun t=>by rw [fixed];exact avoids t) (by rw [fixed];exact contact) ε ep
  refine ⟨⟨T ∘ γ,T.continuous.comp γ.continuous⟩,?_⟩
  intro t
  obtain ⟨gy,pg,low⟩:=curve t
  have eq:=projected (γ t)
  rw [pg,fixed] at eq
  refine ⟨?_,low,?_⟩
  · change 0<T (γ t)
    rw [act];exact side _ gy
  · change β t+T (γ t) • m∈A.leaf x
    rw [eq,sub_add_cancel]
    exact gy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.one_sided_leaf_lifts_normal_to_every_support_plane_path
