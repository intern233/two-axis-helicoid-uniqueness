import TwoAxisHelicoid.PaperGrowingPhysicalBubbleComponents
import TwoAxisHelicoid.PaperRawPolarNestedCurvatureBubbles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance:PreconnectedSpace (cm1OpenDisk 1):=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- For the actual polar marks, any subsequence with curvature length
negligible compared with the distance to the origin has nested true
bubbles whose entire spatial components are controlled on every fixed
normalized radius. -/
theorem raw_isolated_polar_nested_components_all_radii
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
    (m:E3) (axis:m=e1 ∨ m=e3) (flat:IsFlatBlowdownPlane A m 0)

    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ)(emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>Z (w:ℂ))=A.leaf m)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)

    (ct:ContinuousOn φ (A.leaf m)):
    let K:=surfaceCurvatureScale (physicalDiskCartesian Z)
    ∃(κ:ℝ)(p:ℕ→cm1OpenDisk 1),0<κ ∧ κ<1 ∧
      (∀i,0<‖Z (p i)‖ ∧ κ*‖Z (p i)‖ < inner ℝ (Z (p i)) m) ∧
      Tendsto (fun i=>Z (p i)) atTop (𝓝 0) ∧ Tendsto (fun i=>|φ (Z (p i))|) atTop atTop ∧
      ((∀i,0<K (p i)) → Tendsto (fun i=>(K (p i))⁻¹/‖Z (p i)‖) atTop (𝓝 0) →
      ∃(j:ℕ→ℕ)(q:ℕ→cm1OpenDisk 1),StrictMono j ∧
        (∀n:ℕ,let H:ℝ:=(n:ℝ)+1
          2*H^2*K (p (j n))<K (q n) ∧
          HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (p (j n)) (q n) (2*(K (p (j n)))⁻¹/H) ∧
          |φ (Z (q n))-φ (Z (p (j n)))|≤8*(K (p (j n)))⁻¹/H) ∧
        (∀B:ℝ,∀ᶠ n in atTop,(K (q n))⁻¹*B < inner ℝ (Z (q n)) m) ∧
        ∀R:ℝ,0<R → ∀ᶠ n in atTop,∀w∈connectedComponentIn
          ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z (q n)) (R/K (q n))) (q n),
          HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) (q n) w (cm4LemmaII21Radius 2 R/K (q n)) ∧
          K w≤2*K (q n)):=by
  intro K
  obtain ⟨κ,c,p,kp,k1,_,_,cone,shr,flux,get⟩:=raw_isolated_polar_marks_have_nested_curvature_bubbles
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat Z F φ b emb ran geo an rep ct
  refine ⟨κ,p,kp,k1,cone,shr,flux,?_⟩
  intro pos fine
  obtain ⟨j,q,mono,data⟩:=get pos fine
  have grow(n:ℕ):K (p (j n))≤K (q n):=by
    have big:1≤2*((n:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
    exact (le_mul_of_one_le_left (pos _).le big).trans (data n).1.le
  have close(n:ℕ):dist (Z (q n)) (Z (p (j n)))≤2*(K (p (j n)))⁻¹:=by
    have one:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (data n).2.1.dist_le.trans (div_le_self (mul_nonneg (by norm_num) (inv_pos.mpr (pos _)).le) one)
  have room:=physical_polar_secondary_depth (fun t:cm1OpenDisk 1=>Z t) K (p ∘ j) q m flat.1 kp
    (fun n=>cone (j n)) (fun n=>pos (j n)) (fine.comp mono.tendsto_atTop) grow close
  obtain ⟨_,_,_,_,_,_,_,closedSide,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth m axis flat
  have cl:∀z∈closure (range (fun t:cm1OpenDisk 1=>Z t)),0 < inner ℝ z m → z∈range (fun t:cm1OpenDisk 1=>Z t):=by
    change ∀z∈closure (range (fun t:complexUnitDisk=>Z t)),0 < inner ℝ z m → z∈range (fun t:complexUnitDisk=>Z t)
    rw [ran];exact closedSide
  refine ⟨j,q,mono,fun n=>⟨(data n).1,(data n).2.1,(data n).2.2.1⟩,room,?_⟩
  exact growing_physical_bubble_components Z geo emb m flat.1 cl q (fun n=>(pos _).trans_le (grow n)) room
    (fun n=>(data n).2.2.2.1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_polar_nested_components_all_radii
