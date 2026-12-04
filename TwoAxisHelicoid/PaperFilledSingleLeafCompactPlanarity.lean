import TwoAxisHelicoid.PaperCompactCoreAvoidsRegularOrigin
import TwoAxisHelicoid.PaperFilledMinimalLeafNoncompact
import TwoAxisHelicoid.PaperRawCompactSingleLeafEmbeddings

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)
    {x : E3} (xr : x ∈ L \ S)

include hits outside nc unit orth in
/-- Every intrinsic compact subset of an actual globally single-sheeted
leaf, with all of its removable points filled in, embeds in the plane. -/
theorem BlowdownRegularAtlas.filled_single_leaf_compact_planar
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y)
    (small : Tendsto a atTop (𝓝 0)) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ K : Set (RemovableLeafPoint (A.leaf x) S), IsCompact K →
      ∃ f : K → ℝ × ℝ, IsEmbedding f := by
  classical
  let W := RemovableLeafPoint (A.leaf x) S
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_hausdorff finer regular xr
  let _ := A.removableLeaf_isManifold finer regular xr
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeaf_pathConnected xr
  let T := {p : W | p.position ∈ S}
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let i := IntrinsicBlowdownLeaf.toRemovable (A := A) (x := x)
  have rangei : range i = Tᶜ := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact (A.leaf_subset_regular xr q.mem_leaf).2
    · intro hp
      exact ⟨⟨p.position,p.lies.resolve_right (fun h => hp h.1)⟩,RemovableLeafPoint.ext rfl⟩
  have connected : IsPreconnected Tᶜ := rangei ▸ isPreconnected_range
    (A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous
  obtain ⟨cd,dd,_,dc⟩ := A.removableLeaf_punctures_closed_discrete finer regular xr
  obtain ⟨p,origin⟩ : ∃ p : W, ∀ q : W, X q = 0 → q = p := by
    by_cases ex : ∃ p : W, X p = 0
    · obtain ⟨p,hp⟩ := ex
      exact ⟨p,fun q hq => RemovableLeafPoint.ext (hq.trans hp.symm)⟩
    · exact ⟨⟨x,Or.inl (A.mem_leaf_self x)⟩,fun q hq => (ex ⟨q,hq⟩).elim⟩
  intro K ck
  have nonfull : Kᶜ.Nonempty := Set.nonempty_compl.mpr (fun h => A.removableLeaf_noncompact finer regular xr (h ▸ ck))
  obtain ⟨H,good⟩ := raw_compact_core_avoids_extra_point T cd dd dc connected K ck nonfull p
  let Z := X ∘ H
  let K' := Z '' K
  have cont : Continuous Z := (A.removableLeaf_position_immersion finer regular xr).1.continuous.comp H.continuous
  have inLeaf : K' ⊆ A.leaf x := by
    rintro _ ⟨q,k,rfl⟩
    exact (H q).lies.resolve_right (fun v => (good q k).1 v.1)
  have off : (0 : E3) ∉ K' := by
    rintro ⟨q,k,eq⟩
    exact (good q k).2 (origin (H q) eq)
  obtain ⟨f,emb⟩ := actual_compact_single_leaf_in_plane finer A regular hits outside N nc unit orth
    (fun _ k => A.leaf_subset_regular xr (inLeaf k)) (fun z k => single z (inLeaf k)) (ck.image cont) off small
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let j : K → K' := fun q => ⟨Z q,⟨q,q.2,rfl⟩⟩
  have cj : Continuous j := (cont.comp continuous_subtype_val).subtype_mk _
  have inj : Injective j := by
    intro q r eq
    exact Subtype.ext (H.injective (RemovableLeafPoint.ext (congrArg Subtype.val eq)))
  exact ⟨f ∘ j,emb.comp (cj.isClosedEmbedding inj).isEmbedding⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_single_leaf_compact_planar

