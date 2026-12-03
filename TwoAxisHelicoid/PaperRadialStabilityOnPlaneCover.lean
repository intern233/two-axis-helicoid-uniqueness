import TwoAxisHelicoid.PaperTranslatedHarmonicJacobi
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperRadialCoverNegativeJacobiTest
import TwoAxisHelicoid.PaperCompleteHalfstableLeafPlanar

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Matrix Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A smooth plane covering need not be conformal for the leaf metric. The actual harmonic uniformization is tested on its entire-plane and disk alternatives. Radial completeness excludes the disk alternative, while stability on the whole plane detects the physical affine equation. -/
theorem BlowdownRegularAtlas.radial_complete_plane_cover_with_stable_harmonic_tests_flat
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S) (o:E3) (absent:o∉A.leaf x) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,rad.inner q v w=(‖q.position-o‖^2)⁻¹*g.inner q v w) → DifferentialGeometry.RiemannianMetricComplete rad →
      ∀ F:ℂ→IntrinsicBlowdownLeaf A x, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F → IsCoveringMap F →
      (∀ e:OpenPartialHomeomorph ℂ ℂ,e.source=univ → (e.target=univ ∨ e.target=ball (0:ℂ) 1) →
        e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ ℂ → HarmonicImmersionChart (IntrinsicBlowdownLeaf.cartesian A ∘ F) e →
        let W:=IntrinsicBlowdownLeaf.cartesian A ∘ (F ∘ e.symm)
        ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆e.target →
          0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity W z*(φ z)^2) →
      ∃ (n:Fin 3→ℝ) (b:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  try dsimp only
  intro rad form complete F loc cover stable
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let X:=fun q:IntrinsicBlowdownLeaf A x=>q.position-o
  let g:=A.intrinsicLeafInducedMetric reg
  have away (q:IntrinsicBlowdownLeaf A x):X q≠0:=fun h=>absent ((sub_eq_zero.mp h) ▸ q.mem_leaf)
  obtain ⟨sX,actual⟩:=A.translated_position_induces_leaf_metric reg o
  obtain ⟨e,src,tar,real,spec⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  let G:=F ∘ e.symm
  let W:=Y ∘ G
  have energy:=stable e src tar real spec
  rcases tar with entire|disk
  · have specAll (z:ℂ):=spec z (entire ▸ mem_univ _)
    have pl (f:ℂ→ℝ) (sf:ContDiff ℝ ∞ f) (cf:HasCompactSupport f):
        0≤∫ z,planeGradientSq f z-(1:ℝ)*jacobiPotentialDensity W z*(f z)^2:=by
      simpa only [one_mul] using energy f sf cf (entire ▸ subset_univ _)
    have flat:=weighted_stable_entire_harmonic_immersion_planar (fun z=>(specAll z).1)
      (fun z=>(specAll z).2.1) (fun z=>(specAll z).2.2) (show (0:ℝ)<1 by norm_num)
      (product_plane_stability_of_complex_tests (V:=fun z=>(1:ℝ)*jacobiPotentialDensity W z) pl)
    let n:=harmonicChartNormal W 0
    refine ⟨n,n ⬝ᵥ W 0,flat.1,?_⟩
    intro y hy
    obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)
    obtain ⟨η,lifts,_⟩:=cover.exists_path_lifts γ.toContinuousMap 0 γ.source
    let z:=η 1
    have hz:F z=⟨y,hy⟩:=(congrFun lifts 1).trans γ.target
    have h:=flat.2.2 (e z)
    have same:W (e z)=WithLp.ofLp y:=by
      change Y (F (e.symm (e z)))=_
      rw [e.left_inv (src ▸ mem_univ _),hz]
      rfl
    change n ⬝ᵥ (W (e z)-W 0)=0 at h
    rwa [same,dotProduct_sub,sub_eq_zero] at h
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    let Z₀:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
    let Z:=fun w=>Z₀ w-o
    have eq (w:RiemannUnitDisk):X (P w)=Z w:=congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian _).symm
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    have geom (z:ℂ) (hz:z∈unitDiskOpen):HarmonicAt Z z ∧
        (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z):=by
      have orig:=physical_geometry_of_harmonic_immersion_chart e spec (dom z hz)
      exact ⟨orig.1.sub (harmonicAt_const (c:=o)),by simpa only [Z,fderiv_sub_const] using orig.2⟩
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply ContDiffAt.sub _ contDiffAt_const
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr fun j=>(_root_.HarmonicAt.analyticAt ((spec z (dom z hz)).1 j)).contDiffAt
    obtain ⟨φ,sφ,cφ,iφ,neg⟩:=actual_complete_radial_disk_cover_has_unstable_test X sX away g rad complete actual form
      (c:=1) (by norm_num) P lp cp Z eq zs (fun w hw=>(geom w hw).1) (fun w hw=>(geom w hw).2.1) (fun w hw=>(geom w hw).2.2)
    have same:surfaceCartesianEquiv ∘ Z=fun z=>W z-surfaceCartesianEquiv o:=by
      funext z
      change surfaceCartesianEquiv (Z₀ z-o)=W z-surfaceCartesianEquiv o
      rw [map_sub]
      rfl
    have unchanged:jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)=jacobiPotentialDensity W:=by
      rw [same]
      exact (normal_and_jacobi_density_invariant_under_translation W (surfaceCartesianEquiv o)).2
    rw [unchanged] at neg
    exact False.elim (neg.not_ge (by simpa only [one_mul] using energy φ sφ cφ (disk ▸ iφ)))

end TwoAxisHelicoid.Paper
