import TwoAxisHelicoid.PaperRawNormalAxisPlaneCoordinates
import TwoAxisHelicoid.DiskMobiusDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

/-- A globally embedded conformal harmonic disk that parametrizes the
whole positive original-axis leaf and retains its exact physical position. -/
theorem raw_normal_original_axis_global_embedded_conformal_disk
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
    ∃Z:ℂ→E3,Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) ∧
      range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m ∧
      ∀z∈complexUnitDisk,HarmonicAt Z z ∧
        (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
          Injective (fderiv ℝ Z z):=by
  obtain ⟨reg,_,side,_,_,_,full,_,sc⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  let _:=A.intrinsicLeafTopology reg
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have tp(q:IntrinsicBlowdownLeaf A m):0<T q.position:=by rw [act];exact (side _ q.mem_leaf).1
  obtain ⟨d,Z,dZ,geo⟩:=A.simply_connected_one_sided_leaf_has_global_disk_parameter finer reg
    (paper_two_axis_blowdown_singular_origin s horizontal vertical a A.positive shrinks regular) iso regular hits outside
    T (by simp [T,innerSL_apply_norm,flat.1]) tp (full (by simp)) sc
  let H:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  have eqH:H=IntrinsicBlowdownLeaf.position ∘ d:=funext fun w=>(dZ w).symm
  have embH:Topology.IsEmbedding H:=by
    rw [eqH]
    exact (A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth
      (fun y hy=>(side y hy).2)).comp d.isEmbedding
  have ranH:range H=A.leaf m:=by
    ext q
    constructor
    · rintro ⟨w,rfl⟩
      change Z (w:ℂ)∈A.leaf m
      rw [←dZ w]
      exact (d w).mem_leaf
    · intro hy
      obtain ⟨w,hw⟩:=d.surjective (⟨q,hy⟩:IntrinsicBlowdownLeaf A m)
      exact ⟨⟨w.1,w.2⟩,(dZ w).symm.trans (congrArg IntrinsicBlowdownLeaf.position hw)⟩
  exact ⟨Z,embH,ranH,geo⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_normal_original_axis_global_embedded_conformal_disk
