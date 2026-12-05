import TwoAxisHelicoid.PaperEveryActualNonfillableTwoAxisEndHasOneBlowdownWithACompleteSingularLine
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane
import TwoAxisHelicoid.PaperVerticalProfileDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Once true curvature occupies the whole physical axis, each regular
leaf is an entire punctured affine plane and the spatial support is all
of Euclidean three-space. -/
theorem a_complete_true_axis_and_its_singular_planes_foliate_all_of_space
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(unit:‖m‖=1)(conf:∀x∈S,x=inner ℝ x m • m ∧ IsFlatBlowdownPlane A m (inner ℝ x m))
    (full:∀t:ℝ,t • m∈S):
    S=range (fun t:ℝ=>t • m) ∧ L=univ ∧ (∀t:ℝ,IsFlatBlowdownPlane A m t) ∧
      ∀x∈L\S,A.leaf x={z:E3|inner ℝ z m=inner ℝ x m}\S ∧
        ∀v:Fin 3→ℝ,v∈A.tangentPlane x ↔ inner ℝ (coordinateToEuclidean v) m=0:=by
  have ht(t:ℝ):inner ℝ (t • m) m=t:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  have planes(t:ℝ):IsFlatBlowdownPlane A m t:=by simpa only [ht] using (conf _ (full t)).2
  have set:S=range (fun t:ℝ=>t • m):=Subset.antisymm (fun x hx=>⟨inner ℝ x m,(conf _ hx).1.symm⟩) (by rintro _ ⟨t,rfl⟩;exact full t)
  refine ⟨set,eq_univ_of_forall (fun x=>(planes (inner ℝ x m)).2.1 rfl),planes,?_⟩
  intro x xr
  have orth:=(planes (inner ℝ x m)).2.2.2 x xr rfl
  have count:(S∩{z:E3|inner ℝ z m=inner ℝ x m}).Countable:=(countable_singleton (inner ℝ x m • m)).mono (by
    intro z hz
    exact (conf z hz.1).1.trans (congrArg (fun t:ℝ=>t • m) hz.2))
  refine ⟨raw_one_flat_leaf_fills_its_plane finer A regular hits outside xr unit orth count,?_⟩
  let F:Module.Dual ℝ (Fin 3→ℝ):=((innerSL ℝ m).comp coordinateToEuclidean).toLinearMap
  have calcF(v:Fin 3→ℝ):F v=inner ℝ (coordinateToEuclidean v) m:=by change inner ℝ m (coordinateToEuclidean v)=_;exact real_inner_comm _ _
  have Fn:F≠0:=by
    intro eq
    have ht:=DFunLike.congr_fun eq (surfaceCartesianEquiv m)
    have back:coordinateToEuclidean (surfaceCartesianEquiv m)=m:=surfaceCartesianEquiv.symm_apply_apply m
    rw [calcF,back,real_inner_self_eq_norm_sq,unit,one_pow] at ht
    exact one_ne_zero ht
  have incl:A.tangentPlane x≤LinearMap.ker F:=fun v hv=>by
    change F v=0
    rw [calcF]
    exact orth x (A.mem_leaf_self x) v hv
  have dim:=Module.Dual.finrank_ker_add_one_of_ne_zero Fn
  have dim3:Module.finrank ℝ (Fin 3→ℝ)=3:=by simp
  have tan:=A.tangentPlane_finrank xr
  have equal:=Submodule.eq_of_le_of_finrank_le incl (by omega)
  intro v
  rw [equal]
  exact show (F v=0) ↔ _ from by rw [calcF]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_complete_true_axis_and_its_singular_planes_foliate_all_of_space
