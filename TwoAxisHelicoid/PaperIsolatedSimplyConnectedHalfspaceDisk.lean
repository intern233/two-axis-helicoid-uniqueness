import TwoAxisHelicoid.PaperIsolatedSimplyConnectedFullPlane
import TwoAxisHelicoid.PaperHalfspaceLeafProperAndEnds
import TwoAxisHelicoid.PaperSingleLeafGlobalDiskParameter
import TwoAxisHelicoid.PaperHarmonicDiskDirectionalPeriods
import TwoAxisHelicoid.PaperBlowdownSingularOrigin

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- In the isolated-origin case the same nonflat single leaf is globally
parametrized by an injectively immersed harmonic conformal disk. This
disk embeds properly in its strict open halfspace, has all of the supporting
plane in its ideal cluster set and zero directional complex periods. -/
theorem isolated_origin_produces_proper_halfspace_disk_with_zero_complex_periods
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
        (∀ z∈{y:E3 | inner ℝ y m=0},∀ K:Set RiemannUnitDisk,IsCompact K →
          z∈closure ((fun w:RiemannUnitDisk => Z (w:ℂ)) '' Kᶜ)) ∧
        (∀ (T:E3→L[ℝ]ℝ) (w:ℂ) (γ:PiecewiseComplexPath (ball (0:ℂ) 1) w w),
          γ.integral (scalarComplexCoefficient (T ∘ Z))=0) ∧
        ∃ p : ∀ w:RiemannUnitDisk,0 < inner ℝ (Z (w:ℂ)) m,
          IsClosedEmbedding (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict (fun w:RiemannUnitDisk=>Z (w:ℂ)) p) ∧
          IsProperMap (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict (fun w:RiemannUnitDisk=>Z (w:ℂ)) p)) := by
  obtain ⟨n,m,x,coord,sign,flat,reg,side,nf,acc,closed,sc⟩ :=
    isolated_origin_produces_simply_connected_single_leaf_on_full_coordinate_plane s horizontal vertical
      finer positive shrinks A iso blowup regular hits outside N nc unit orth
  have um : ‖m‖=1 := by rcases sign with rfl|rfl; exact flat.1; simpa using flat.1
  have accm : {v:E3|inner ℝ v m=0} ⊆ closure (A.leaf x) := by
    rcases sign with rfl|rfl
    · exact acc
    · simpa only [inner_neg_right,neg_eq_zero] using acc
  have at0 := paper_two_axis_blowdown_singular_origin s horizontal vertical a positive shrinks regular
  let _ := A.intrinsicLeafTopology reg
  let T := innerSL ℝ m
  have bound : ‖T‖≤1 := by simp [T,innerSL_apply_norm,um]
  have tp (q:IntrinsicBlowdownLeaf A x) : 0<T q.position := by
    change 0 < inner ℝ m q.position
    rw [real_inner_comm]
    exact (side _ q.mem_leaf).1
  obtain ⟨h,Z,agree,geo⟩ := A.simply_connected_one_sided_leaf_has_global_disk_parameter
    finer reg at0 iso regular hits outside T bound tp (accm (by simp)) sc
  let K (w:RiemannUnitDisk): E3 := Z (w:ℂ)
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have eqK : X ∘ h = K := funext agree
  have emb : IsEmbedding K := eqK ▸
    (A.single_leaf_position_isEmbedding finer reg (fun y hy => regular y hy.2) hits N nc unit orth
      (fun y hy => (side y hy).2)).comp h.isEmbedding
  have rangeK : range K = A.leaf x := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      change Z (w:ℂ) ∈ A.leaf x
      rw [← agree w]
      exact (h w).mem_leaf
    · intro hy
      obtain ⟨w,hw⟩ := h.surjective (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)
      exact ⟨w,(agree w).symm.trans (congrArg X hw)⟩
  have hp (w:RiemannUnitDisk) : 0 < inner ℝ (K w) m := (side _ (rangeK ▸ mem_range_self w)).1
  have outcome := strict_halfspace_embedding_closure_and_properness emb m um hp
    (by simpa only [rangeK] using closed) (by simpa only [rangeK] using accm)
  exact ⟨n,m,x,coord,sign,flat,reg,side,nf,h,Z,agree,geo,outcome.2.2.2.1,
    fun U w γ => harmonic_disk_all_directional_complex_periods_zero (fun z hz => (geo z hz).1) U w γ,
    hp,outcome.2.1,outcome.2.2.1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_produces_proper_halfspace_disk_with_zero_complex_periods
