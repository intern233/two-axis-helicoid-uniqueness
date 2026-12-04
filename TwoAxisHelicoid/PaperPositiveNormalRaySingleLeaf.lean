import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A positive normal ray of multiplicity-one support points belongs to a single
regular leaf. When the leaf stays on its strict side and the only possible
singularity is the origin, the leaf cannot be planar. -/
theorem BlowdownRegularAtlas.single_normal_ray_on_strict_side_is_one_nonflat_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (unit:‖m‖=1) (ray:∀t:ℝ,0<t → t • m ∈ L)
    (single:∀t:ℝ,0<t → ¬HasDoubleNormalSheets s N a l S L (t • m))
    (side:∀y∈A.leaf m,0 < inner ℝ y m) :
    (∀t:ℝ,0<t → t • m ∈ A.leaf m) ∧
    (¬∃ k:E3,‖k‖=1 ∧ ∀z∈A.leaf m,∀v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) :=by
  have mn:m≠0:=fun h=>by rw [h,norm_zero] at unit; exact zero_ne_one unit
  have nons(t:ℝ)(ht:0<t):t • m∉S:=fun h=> (smul_ne_zero ht.ne' mn) (iso h)
  let R:=Set.Ioi (0:ℝ)
  let f:R→E3:=fun t=>(t:ℝ) • m
  have cf:Continuous f:=continuous_subtype_val.smul continuous_const
  let _ : PreconnectedSpace R:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have lc:IsLocallyConstant (fun t:R=>A.leaf (f t)):=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have reg:f t∈L\S:=⟨ray _ t.2,nons _ t.2⟩
    have notacc:f t∉closure (L\A.leaf (f t)):=fun h=>single _ t.2
      (accumulating_leaves_force_actual_double_normal_sheets finer A reg (regular _ reg.2) hits N nc un orth h)
    have stay:=cf.continuousAt (isClosed_closure.isOpen_compl.mem_nhds notacc)
    filter_upwards [stay] with u hu
    have mem:f u∈A.leaf (f t):=by
      by_contra fail
      exact hu (subset_closure ⟨ray _ u.2,fail⟩)
    exact (A.leaf_eq_or_disjoint _ _).resolve_right (fun d=>Set.disjoint_left.mp d (A.mem_leaf_self _) mem)
  have point(t:ℝ)(ht:0<t):t • m∈A.leaf m:=by
    have eq:=lc.apply_eq_of_preconnectedSpace (⟨t,ht⟩:R) (⟨1,show (0:ℝ)<1 from zero_lt_one⟩:R)
    change A.leaf (t • m)=A.leaf ((1:ℝ) • m) at eq
    rw [one_smul] at eq
    rw [←eq]
    exact A.mem_leaf_self _
  refine ⟨point,?_⟩
  rintro ⟨k,uk,plane⟩
  have base:m∈L\S:=by change m∈L ∧ m∉S; simpa only [one_smul] using And.intro (ray 1 zero_lt_one) (nons 1 zero_lt_one)
  have count:S.Countable:=(countable_singleton (0:E3)).mono iso
  have eq:=raw_one_flat_leaf_fills_its_plane finer A regular hits outside base uk plane (count.mono inter_subset_left)
  have twice:=point 2 (by norm_num)
  rw [eq] at twice
  have h:inner ℝ ((2:ℝ) • m) k=inner ℝ m k:=twice.1
  rw [real_inner_smul_left] at h
  have zero:inner ℝ m k=0:=by linarith
  have negmem: -m∈A.leaf m:=by
    rw [eq]
    exact ⟨by change inner ℝ (-m) k=inner ℝ m k; rw [inner_neg_left,zero,neg_zero],
      fun hs=>mn (neg_eq_zero.mp (iso hs))⟩
  have bad:=side _ negmem
  rw [inner_neg_left,real_inner_self_eq_norm_sq,unit] at bad
  norm_num at bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_normal_ray_on_strict_side_is_one_nonflat_leaf
