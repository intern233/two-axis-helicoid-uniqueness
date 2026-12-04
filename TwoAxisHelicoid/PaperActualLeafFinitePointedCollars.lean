import TwoAxisHelicoid.PaperRegularTruncationOfActualLeaf
import TwoAxisHelicoid.PaperRegularDomainNonpositivePhysicalMetric
import TwoAxisHelicoid.PaperComponentTruncationPlaneCover
import TwoAxisHelicoid.PaperBoundedComponentHarmonicDisk
import TwoAxisHelicoid.PaperInnerBallInTruncationComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every finite ball for a complete metric on an actual leaf lies in a
domain admitting a pointed, genuinely harmonic and conformal disk cover. -/
theorem BlowdownRegularAtlas.actual_leaf_finite_pointed_conformal_cover
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L\S) (o:E3) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∀ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),DifferentialGeometry.RiemannianMetricComplete k →
      ∀ q:IntrinsicBlowdownLeaf A x,∀ R>0,∃ (U:Set (IntrinsicBlowdownLeaf A x)) (F:RiemannUnitDisk→IntrinsicBlowdownLeaf A x)
        (_loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (inside:∀ z,F z∈U),
        IsCoveringMap (fun z:RiemannUnitDisk=>(⟨F z,inside z⟩:U)) ∧
        F ⟨0,mem_ball_self zero_lt_one⟩=q ∧
        ({w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R)}⊆U) ∧
        ∃ Z:ℂ→E3,(∀ z:RiemannUnitDisk,(F z).position-o=Z z) ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
        (∀ z∈unitDiskOpen,HarmonicAt Z z) ∧
        (∀ z∈unitDiskOpen,⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        (∀ z∈unitDiskOpen,Injective (fderiv ℝ Z z)) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:LocallyCompactSpace (IntrinsicBlowdownLeaf A x):=ChartedSpace.locallyCompactSpace ℂ _
  let _:SecondCountableTopology (IntrinsicBlowdownLeaf A x):=(A.intrinsicLeaf_countability reg).2
  let _:NeZero (Module.finrank ℝ ℂ):=⟨ne_of_gt Module.finrank_pos⟩
  intro k complete q R rp
  let B: Set (IntrinsicBlowdownLeaf A x):={w|riemannianEDistOf k q w≤ENNReal.ofReal (2*R+1)}
  have cb:IsCompact B:=DifferentialGeometry.RiemannianMetricComplete.closedEBall_isCompact complete q _
  obtain ⟨ρ,sr,room,ck,regular⟩:=A.intrinsicLeaf_has_regular_compact_truncation reg B cb
  let U:TopologicalSpace.Opens (IntrinsicBlowdownLeaf A x):=⟨{v|0<ρ v},isOpen_lt continuous_const sr.continuous⟩
  let _:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
  have pq:q∈U:=room (by
    change riemannianEDistOf k q q≤_
    rw [riemannianEDistOf_self]
    exact bot_le)
  let X:IntrinsicBlowdownLeaf A x→E3:=fun w=>w.position
  have physical:∀ p v w,(A.intrinsicLeafInducedMetric reg).inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X p w):=by
    intro p v w
    rfl
  have charts(p:IntrinsicBlowdownLeaf A x)(z:ℂ)(hz:z∈(chartAt ℂ p).target):
      let Y:=X ∘ (chartAt ℂ p).symm
      HarmonicAt Y z ∧ (⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖) ∧ Injective (fderiv ℝ Y z):=by
    let e:=chartAt ℂ p
    let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
    have same:X ∘ e.symm=coordinateToEuclidean ∘ (Y ∘ e.symm):=funext fun _=>(surfaceEuclidean_toCartesian _).symm
    rw [show X ∘ (chartAt ℂ p).symm=_ from same]
    exact physical_geometry_of_harmonic_immersion_chart e (A.intrinsicLeaf_chart_geometry reg e (chart_mem_atlas ℂ p)).2 hz
  obtain ⟨h,full,K⟩:=regular_domain_has_complete_nonpositive_physical_metric X (A.intrinsicLeaf_position_immersion reg).1
    (A.intrinsicLeafInducedMetric reg) physical charts ρ sr U (fun _=>Iff.rfl) ck regular
  obtain ⟨F,loc,j,mark,inF,cf⟩:=component_of_nonpositive_domain_smooth_plane_cover U q pq h full K
  obtain ⟨P,ld,inside,cv,cent,Z,physical,sc,harm,iso,inj⟩:=A.bounded_leaf_plane_cover_has_pointed_disk reg o
    (connectedComponentIn (U:Set _) q) (closure (U:Set _)) ck
    ((connectedComponentIn_subset _ _).trans subset_closure) F loc j inF cf
  exact ⟨_,P,ld,inside,cv,cent.trans mark,twice_radius_ball_in_marked_component k q rp.le room,Z,physical,sc,harm,iso,inj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_leaf_finite_pointed_conformal_cover
