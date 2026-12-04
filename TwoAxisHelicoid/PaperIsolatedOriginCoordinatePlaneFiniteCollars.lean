import TwoAxisHelicoid.PaperActualDoubleLeafPlanarityFromFiniteCollars
import TwoAxisHelicoid.PaperOriginalDoubleCoordinateBranch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric MeasureTheory Manifold Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- For the genuine two-axis source and its geometric blowdown, pointed
isothermal collars on finite radial balls imply one of the three full
coordinate blowdown planes. -/
theorem isolated_origin_coordinate_plane_of_pointed_finite_collars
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
    (collars:∀ (x:E3) (reg:x∈L \ S),
      letI:=A.intrinsicLeafTopology reg
      letI:=A.intrinsicLeafChartedSpace reg
      letI:=A.intrinsicLeaf_isManifold reg
      letI:=A.intrinsicLeaf_hausdorff reg
      letI:=(A.intrinsicLeaf_countability reg).1
      ∀ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ u v w,k.inner u v w=(‖u.position‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner u v w) →
      DifferentialGeometry.RiemannianMetricComplete k →
      ∀ q:IntrinsicBlowdownLeaf A x,∀ R>0,∃ (U:Set (IntrinsicBlowdownLeaf A x)) (F:RiemannUnitDisk→IntrinsicBlowdownLeaf A x)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) ∧
        F ⟨0,mem_ball_self zero_lt_one⟩=q ∧
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(F z).position=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
        (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z))):
    IsFlatBlowdownPlane A e1 0 ∨ IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0 ∨ IsFlatBlowdownPlane A e3 0 := by
  have split:=isolated_origin_coordinate_plane_or_nonplanar_double_leaf s horizontal vertical finer shrinks A iso blowup regular hits outside N nc unit orth
  rcases split with ⟨x,double,nf⟩|planes
  · let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
    have flat:=A.single_singular_limit_actual_double_leaf_planar_of_finite_covers nc unit orth finer regular hits outside double.1 p double 0 (inter_subset_right.trans iso) (by
      simpa only [sub_zero] using collars x double.1)
    exact (nf flat).elim
  · exact planes

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_coordinate_plane_of_pointed_finite_collars
