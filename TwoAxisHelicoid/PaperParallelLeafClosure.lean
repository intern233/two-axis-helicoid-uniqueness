import TwoAxisHelicoid.PaperBlowdownLaminationLeaves

import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology RealInnerProductSpace

/-- If the regular sheets over a plane have a common normal, accumulation along the plane
can only add singular points. This derives relative closedness from the closed spatial
limit and openness of the neighboring leaves. -/
theorem BlowdownRegularAtlas.leaf_eq_closure_inter_plane_sdiff_of_parallel
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (hx : x ∈ L \ S)
    (hn : ‖n‖ = 1)
    (horth : ∀ y ∈ L \ S, ⟪y, n⟫ = ⟪x, n⟫ →
      ∀ z ∈ A.leaf y, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n⟫ = 0) :
    A.leaf x = closure (A.leaf x) ∩ ({y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S) := by
  have hplane := A.leaf_contained_in_plane_of_constant_normal x n (horth x hx rfl)
  have hL : closure (A.leaf x) ⊆ L :=
    closure_minimal (fun z hz => (A.leaf_subset_regular hx hz).1) A.closedL
  apply Subset.antisymm
  · intro y hy
    exact ⟨subset_closure hy, hplane y hy, (A.leaf_subset_regular hx hy).2⟩
  · rintro y ⟨hyc, hyplane, hyS⟩
    change ⟪y, n⟫ = ⟪x, n⟫ at hyplane
    have hyreg : y ∈ L \ S := ⟨hL hyc, hyS⟩
    obtain ⟨W, hWo, hW⟩ := A.leaf_open_in_plane_of_constant_normal hyreg hn (horth y hyreg hyplane)
    have hyW : y ∈ W := (hW ▸ A.mem_leaf_self y).1
    obtain ⟨z, hzW, hzx⟩ := (mem_closure_iff.mp hyc) W hWo hyW
    have hzy : z ∈ A.leaf y := hW.symm ▸ ⟨hzW, (hplane z hzx).trans hyplane.symm⟩
    rcases A.leaf_eq_or_disjoint x y with heq | hdis
    · exact heq.symm ▸ A.mem_leaf_self y
    · exact (Set.disjoint_left.mp hdis hzx hzy).elim

/-- Parallel regular sheets fill the whole connected punctured plane through each of
their points. Relative closedness is a conclusion of the preceding theorem. -/
theorem BlowdownRegularAtlas.leaf_eq_plane_sdiff_of_parallel
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (hx : x ∈ L \ S)
    (hn : ‖n‖ = 1)
    (horth : ∀ y ∈ L \ S, ⟪y, n⟫ = ⟪x, n⟫ →
      ∀ z ∈ A.leaf y, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n⟫ = 0)
    (hconn : IsPreconnected ({y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S)) :
    A.leaf x = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S := by
  exact A.leaf_eq_plane_sdiff_singular_of_closed hx hn (horth x hx rfl) hconn
    ⟨_, isClosed_closure, A.leaf_eq_closure_inter_plane_sdiff_of_parallel hx hn horth⟩


/-- A plane minus a singular set with countable intersection is path connected. The
singular set in the ambient space can itself be uncountable. -/
theorem isPathConnected_plane_sdiff_of_countable_slice {x n : E3} (hn : ‖n‖ = 1)
    {S : Set E3} (hc : (S ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}).Countable) :
    IsPathConnected ({y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S) := by
  let K := normalReferencePlane n
  let g : K → E3 := fun v => (v : E3) + x
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (add_right_cancel h)
  have hp : ∀ v : K, ⟪g v, n⟫ = ⟪x, n⟫ := by
    intro v
    rw [show g v = (v : E3) + x from rfl, inner_add_left, (normalReferencePlane_mem n _).mp v.property, zero_add]
  have hsub : g ⁻¹' S ⊆ g ⁻¹' (S ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}) := by
    intro v hv
    exact ⟨hv, hp v⟩
  have hc' : (g ⁻¹' S).Countable := (hc.preimage hg).mono hsub
  have hr : 1 < Module.rank ℝ K := Module.one_lt_rank_of_one_lt_finrank (by
    change 1 < Module.finrank ℝ (normalReferencePlane n)
    rw [normalReferencePlane_finrank hn]
    decide)
  have himage : g '' ((g ⁻¹' S)ᶜ) = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hp v, hv⟩
    · rintro ⟨hp', hS⟩
      change ⟪y, n⟫ = ⟪x, n⟫ at hp'
      have hK : y - x ∈ K := (normalReferencePlane_mem n _).mpr (by rw [inner_sub_left, hp', sub_self])
      have heq : g ⟨y - x, hK⟩ = y := sub_add_cancel y x
      exact ⟨⟨y - x, hK⟩, fun hv => hS (heq ▸ hv), heq⟩
  rw [← himage]
  have hgcont : Continuous g := continuous_subtype_val.add continuous_const
  exact (hc'.isPathConnected_compl_of_one_lt_rank hr).image' hgcont.continuousOn

theorem BlowdownRegularAtlas.leaf_eq_plane_sdiff_of_parallel_countable_slice
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x n : E3} (hx : x ∈ L \ S)
    (hn : ‖n‖ = 1)
    (horth : ∀ y ∈ L \ S, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫ = 0)
    (hc : (S ∩ {y : E3 | ⟪y, n⟫ = ⟪x, n⟫}).Countable) :
    A.leaf x = {y : E3 | ⟪y, n⟫ = ⟪x, n⟫} \ S :=
  A.leaf_eq_plane_sdiff_of_parallel hx hn
    (fun _ hy _ z hz => horth z (A.leaf_subset_regular hy hz))
    (isPathConnected_plane_sdiff_of_countable_slice hn hc).isConnected.isPreconnected

end TwoAxisHelicoid.Paper
