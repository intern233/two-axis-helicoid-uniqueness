import TwoAxisHelicoid.PaperSingleLeafIntrinsicSimplyConnected
import TwoAxisHelicoid.PaperIsolatedCoordinatePlaneSingleLeaf
import TwoAxisHelicoid.PaperNonflatSingleLeafFillsBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- In an isolated-origin blowdown there is a nonplanar, genuinely single leaf with the whole supporting coordinate plane in its closure. -/
theorem isolated_origin_produces_simply_connected_single_leaf_on_full_coordinate_plane
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (positive:∀ j,0<a j) (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0) :
    ∃ (n m x:E3),(n=e1 ∨ n=coordinateToEuclidean ![0,1,0] ∨ n=e3) ∧
      (m=n ∨ m=-n) ∧ IsFlatBlowdownPlane A n 0 ∧ ∃ reg : x∈L\S,
      (∀ y∈A.leaf x,0<⟪y,m⟫_ℝ ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,k⟫_ℝ=0) ∧
      ({v:E3|⟪v,n⟫_ℝ=0}⊆closure (A.leaf x)) ∧
      (∀ y∈closure (A.leaf x),0<⟪y,m⟫_ℝ → y∈A.leaf x) ∧
      (letI := A.intrinsicLeafTopology reg; SimplyConnectedSpace (IntrinsicBlowdownLeaf A x)) := by
  obtain ⟨n,coord,flat,off,above,below,x,rx,xoff,_,nf⟩ :=
    isolated_origin_forces_nonflat_single_leaf_off_coordinate_plane s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth
  have members (y:E3) (h:y∈A.leaf x) : y∈L := (A.leaf_subset_regular rx h).1
  have finish (m:E3) (sign:m=n ∨ m= -n) (fm:IsFlatBlowdownPlane A m 0)
      (pos:∀ y∈A.leaf x, 0<⟪y,m⟫_ℝ)
      (sing:∀ y∈A.leaf x, ¬HasDoubleNormalSheets s N a l S L y)
      (closed:∀ y∈closure (A.leaf x), 0<⟪y,m⟫_ℝ → y∈A.leaf x) :
      ∃ (n m x:E3),(n=e1 ∨ n=coordinateToEuclidean ![0,1,0] ∨ n=e3) ∧
        (m=n ∨ m= -n) ∧ IsFlatBlowdownPlane A n 0 ∧ ∃ reg : x∈L\S,
        (∀ y∈A.leaf x,0<⟪y,m⟫_ℝ ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
        (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,k⟫_ℝ=0) ∧
        ({v:E3|⟪v,n⟫_ℝ=0}⊆closure (A.leaf x)) ∧
        (∀ y∈closure (A.leaf x),0<⟪y,m⟫_ℝ → y∈A.leaf x) ∧
        (letI := A.intrinsicLeafTopology reg; SimplyConnectedSpace (IntrinsicBlowdownLeaf A x)) := by
    have whole := A.nonflat_single_halfspace_leaf_accumulates_on_whole_plane finer iso rx regular hits outside
      N nc unit orth sing m fm.1 pos closed nf
    refine ⟨n,m,x,coord,sign,flat,rx,fun y hy => ⟨pos y hy,sing y hy⟩,nf,?_,closed,?_⟩
    · rcases sign with rfl | rfl
      · exact whole
      · simpa only [inner_neg_right,neg_eq_zero] using whole
    · exact A.one_sided_single_leaf_intrinsically_simply_connected finer rx regular hits outside N nc unit orth
        sing positive shrinks m fm.1 pos closed
  rcases lt_or_gt_of_ne xoff with xn|xp
  · have fm:IsFlatBlowdownPlane A (-n) 0 := by simpa only [neg_zero] using flat_plane_neg_normal A flat
    have pos := regular_leaf_strictly_above_flat_plane A fm rx (by rw [inner_neg_right];linarith)
    apply finish (-n) (Or.inr rfl) fm pos
    · intro y hy
      apply off y (members y hy)
      have h := pos y hy
      rw [inner_neg_right] at h
      linarith
    · intro y hy yp
      have yy:⟪y,n⟫_ℝ<0 := by rw [inner_neg_right] at yp;linarith
      have h : y∈closure (A.leaf x)∩{z:E3|⟪z,n⟫_ℝ<0} := ⟨hy,yy⟩
      rw [below x rx.1 xn] at h
      exact h.1
  · have pos := regular_leaf_strictly_above_flat_plane A flat rx xp
    apply finish n (Or.inl rfl) flat pos
    · exact fun y hy => off y (members y hy) (pos y hy).ne'
    · intro y hy yp
      have h : y∈closure (A.leaf x)∩{z:E3|0<⟪z,n⟫_ℝ} := ⟨hy,yp⟩
      rw [above x rx.1 xp] at h
      exact h.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_produces_simply_connected_single_leaf_on_full_coordinate_plane
