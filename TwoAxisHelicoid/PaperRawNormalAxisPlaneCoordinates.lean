import TwoAxisHelicoid.PaperNormalRayPlaneCoordinates
import TwoAxisHelicoid.PaperRawNormalAxisUniquePositiveLeaf
import TwoAxisHelicoid.PaperSingleLeafGlobalDiskParameter
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology
open scoped RealInnerProductSpace Topology Manifold

/-- One global topological coordinate on the entire positive part of the
actual blowdown straightens the prescribed positive axis, with exact
logarithmic height parametrization. The signed imaginary coordinate
therefore distinguishes the two sides of the axis within the leaf. -/
theorem raw_normal_original_axis_global_plane_coordinates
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
    ∃ X : ℂ → E3, Topology.IsEmbedding X ∧ range X = L ∩ {v:E3 | 0 < inner ℝ v m} ∧
      (∀ t : ℝ, X (t:ℂ) = Real.exp t • m) ∧
      (∀ z : ℂ, X z ∈ range (fun t:ℝ => t • m) ↔ z.im=0) := by
  obtain ⟨reg,ray,side,_,_,_,full,_,sc⟩ :=
    isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf s horizontal vertical
      finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have eq := raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical
    finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have at0 := paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular
  let _ := A.intrinsicLeafTopology reg
  let T := innerSL ℝ m
  have bound : ‖T‖≤1 := by simp [T,innerSL_apply_norm,flat.1]
  have tp (q:IntrinsicBlowdownLeaf A m) : 0 < T q.position := by
    change 0 < inner ℝ m q.position
    rw [real_inner_comm]
    exact (side _ q.mem_leaf).1
  obtain ⟨d,Z,_,_⟩ := A.simply_connected_one_sided_leaf_has_global_disk_parameter
    finer reg at0 iso regular hits outside T bound tp (full (by simp)) sc
  let u : ℂ ≃ₜ IntrinsicBlowdownLeaf A m := (Homeomorph.unitBall (E:=ℂ)).trans d
  let W : ℂ → E3 := IntrinsicBlowdownLeaf.position ∘ u
  have emb : Topology.IsEmbedding W :=
    (A.single_leaf_position_isEmbedding finer reg (fun y hy => regular y hy.2) hits N nc unit orth
      (fun y hy => (side y hy).2)).comp u.isEmbedding
  have ran : range W=A.leaf m := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (u z).mem_leaf
    · intro hy
      obtain ⟨z,hz⟩ := u.surjective (⟨y,hy⟩ : IntrinsicBlowdownLeaf A m)
      exact ⟨z,congrArg IntrinsicBlowdownLeaf.position hz⟩
  obtain ⟨e,straight,ax⟩ := embedded_positive_normal_ray_straightens W emb m flat.1
    (fun z => (side _ (ran ▸ mem_range_self z)).1) (fun t ht => ran ▸ ray t ht)
  refine ⟨W ∘ e,emb.comp e.isEmbedding,?_,straight,ax⟩
  rw [range_comp,e.surjective.range_eq,image_univ,ran,eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_global_plane_coordinates
