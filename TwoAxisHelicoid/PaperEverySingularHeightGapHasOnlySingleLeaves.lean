import TwoAxisHelicoid.PaperRawSingularHeightsExactlyFlatLevels
import TwoAxisHelicoid.PaperEveryDoubleSheetHeightIsGenuinelyFlat
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import Mathlib.Topology.LocallyConstant.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Every supported point over a gap of the singular heights is regular
and has multiplicity one. Each connected portion of support in that gap
belongs to a single actual leaf; in particular every continuous segment
of the material axis between two neighboring singular heights does so. -/
theorem raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset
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
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m)):
    let G:={x:E3|x∈L ∧ (inner ℝ x m) • m∉S}
    (∀x∈G,x∉S ∧ ¬HasDoubleNormalSheets s N a l S L x) ∧
      (∀K:Set E3,IsPreconnected K→K⊆G→∀x∈K,∀y∈K,y∈A.leaf x):=by
  intro G
  have eq:=(raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis fp conf).2.2.2
  have single(x:E3)(hx:x∈G):x∉S ∧ ¬HasDoubleNormalSheets s N a l S L x:=by
    refine ⟨fun sx=>hx.2 ((conf x sx).1 ▸ sx),fun dx=>hx.2 ((eq _).mpr ?_)⟩
    exact raw_double_sheet_point_yields_flat_plane_at_its_own_height s finer shrinks A blowup regular hits outside
      nc un orth fp dx
  refine ⟨single,?_⟩
  intro K ck sub x kx y ky
  let _ : PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp ck
  have lc:IsLocallyConstant (fun p:K=>A.leaf (p:E3)):=by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    have pr:p.val∈L\S:=⟨(sub p.property).1,(single p (sub p.property)).1⟩
    have repel:(p:E3)∉closure (L\A.leaf p):=fun h=>(single p (sub p.property)).2
      (accumulating_leaves_force_actual_double_normal_sheets finer A pr (regular _ pr.2) hits N nc un orth h)
    have stay:=continuous_subtype_val.continuousAt (isClosed_closure.isOpen_compl.mem_nhds repel)
    filter_upwards [stay] with u hu
    have inside:(u:E3)∈A.leaf p:=by
      by_contra miss
      exact hu (subset_closure ⟨(sub u.property).1,miss⟩)
    exact (A.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (A.mem_leaf_self _) inside
  have samen:=lc.apply_eq_of_preconnectedSpace (⟨y,ky⟩:K) (⟨x,kx⟩:K)
  change A.leaf y=A.leaf x at samen
  rw [←samen];exact A.mem_leaf_self _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset
