import TwoAxisHelicoid.PaperIsolatedSimplyConnectedHalfspaceDisk
import TwoAxisHelicoid.PaperOpenHalfspaceLeafHeightRange

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The very same proper embedded disk selected by the two-axis blowdown
meets every positive plane parallel to its support plane. -/
theorem isolated_origin_produces_proper_halfspace_disk_meeting_every_positive_level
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
      (m=n ∨ m= -n) ∧ IsFlatBlowdownPlane A n 0 ∧ ∃ reg : x∈L\S,
      (∀ y∈A.leaf x,0 < inner ℝ y m ∧ ¬HasDoubleNormalSheets s N a l S L y) ∧
      (¬∃ k:E3,‖k‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) k=0) ∧
      (letI := A.intrinsicLeafTopology reg
       ∃ (h : RiemannUnitDisk ≃ₜ IntrinsicBlowdownLeaf A x) (Z : ℂ → E3),
        (∀ w, (h w).position=Z (w:ℂ)) ∧
        (∀ z∈ball (0:ℂ) 1, HarmonicAt Z z ∧
          (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
          Function.Injective (fderiv ℝ Z z)) ∧
        (∀ t:ℝ,0<t → ∃ w:RiemannUnitDisk,inner ℝ (Z (w:ℂ)) m=t) ∧
        (∀ z∈{y:E3 | inner ℝ y m=0},∀ K:Set RiemannUnitDisk,IsCompact K →
          z∈closure ((fun w:RiemannUnitDisk => Z (w:ℂ)) '' Kᶜ)) ∧
        (∀ (T:E3→L[ℝ]ℝ) (w:ℂ) (γ:PiecewiseComplexPath (ball (0:ℂ) 1) w w),
          γ.integral (scalarComplexCoefficient (T ∘ Z))=0) ∧
        ∃ p : ∀ w:RiemannUnitDisk,0 < inner ℝ (Z (w:ℂ)) m,
          IsClosedEmbedding (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict (fun w:RiemannUnitDisk=>Z (w:ℂ)) p) ∧
          IsProperMap (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict (fun w:RiemannUnitDisk=>Z (w:ℂ)) p)) := by
  obtain ⟨n,m,x,coord,sign,flat,reg,side,nf,h,Z,agree,geo,acc,periods,hp,emb,proper⟩ :=
    isolated_origin_produces_proper_halfspace_disk_with_zero_complex_periods s horizontal vertical
      finer positive shrinks A iso blowup regular hits outside N nc unit orth
  let _:=A.intrinsicLeafTopology reg
  have um : ‖m‖=1 := by rcases sign with rfl|rfl; exact flat.1; simpa using flat.1
  have px (q:IntrinsicBlowdownLeaf A x) : 0 < inner ℝ q.position m := (side _ q.mem_leaf).1
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let H := {v:E3|0 < inner ℝ v m}
  let K (w:RiemannUnitDisk):E3 := Z (w:ℂ)
  have orig : H.codRestrict X px = H.codRestrict K hp ∘ h.symm := by
    funext v
    apply Subtype.ext
    change v.position = Z (h.symm v:ℂ)
    simpa only [Homeomorph.apply_symm_apply] using agree (h.symm v)
  have prop : IsProperMap (H.codRestrict X px) := orig ▸ proper.comp h.symm.isClosedEmbedding.isProperMap
  have zero : (0:E3)∈closure (A.leaf x) := by
    apply closure_mono (s:=(fun w:RiemannUnitDisk=>Z (w:ℂ)) '' (∅:Set RiemannUnitDisk)ᶜ) _ (acc 0 (by simp) ∅ isCompact_empty)
    rintro y ⟨w,_,rfl⟩
    change Z (w:ℂ) ∈ A.leaf x
    rw [←agree w]
    exact (h w).mem_leaf
  refine ⟨n,m,x,coord,sign,flat,reg,side,nf,h,Z,agree,geo,?_,acc,periods,hp,emb,proper⟩
  intro t ht
  obtain ⟨y,hy,hit⟩ := A.proper_open_halfspace_leaf_realizes_positive_heights reg m um
    (fun z hz=>(side z hz).1) zero prop t ht
  let q : IntrinsicBlowdownLeaf A x := ⟨y,hy⟩
  refine ⟨h.symm q,?_⟩
  rw [←agree,Homeomorph.apply_symm_apply]
  exact hit

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_produces_proper_halfspace_disk_meeting_every_positive_level
