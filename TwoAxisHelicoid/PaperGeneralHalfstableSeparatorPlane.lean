import TwoAxisHelicoid.PaperGeneralSeparatorHeightCover
import TwoAxisHelicoid.PaperGeneralSeparatorHarmonicParameter
import TwoAxisHelicoid.PaperActualStableCoverDiskExcluded
import TwoAxisHelicoid.PaperHalfspaceEntireLiouville
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A smooth connected minimal surface in an open halfspace whose
radially rescaled induced metric is complete has constant height if it
satisfies the intrinsic half-stability inequality. The planar covering
and conformal disk alternative are both derived from the immersion. -/
theorem radial_complete_halfstable_minimal_immersion_has_constant_height
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]
    (Y : M → Fin 3 → ℝ) (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (im : ∀ p, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (T : E3 →L[ℝ] ℝ) (unit : ‖T‖≤1) (positive : ∀ p,0<T (coordinateToEuclidean (Y p)))
    (g rad : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (actual : ∀ p v w, g.inner p v w=
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (coordinateToEuclidean ∘ Y) p w))
    (form : ∀ p v w,rad.inner p v w=(‖coordinateToEuclidean (Y p)‖^2)⁻¹*g.inner p v w)
    (complete : RiemannianMetricComplete rad)
    {k : ℝ} (half : 1/2≤k)
    (stable : ∀ u:M→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>k*(-2*surfaceGaussianCurvature g p)) u) :
    ∃ h:ℝ,0<h ∧ ∀ p:M,T (coordinateToEuclidean (Y p))=h := by
  let X := coordinateToEuclidean ∘ Y
  have sx : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X := coordinateToEuclidean.contDiff.contMDiff.comp sm
  obtain ⟨F,onto,cover,loc⟩ := radial_complete_positive_minimal_immersion_plane_cover Y sm im minimal T unit positive g rad actual form complete
  obtain ⟨e,src,tar,real,spec⟩ := harmonic_parameter_on_plane_cover_of_minimal_immersion Y sm im minimal F loc
  let Z:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
  have position_eq (z:ℂ):X (F (e.symm z))=Z z:=rfl
  have geometry (z:ℂ) (hz:z∈e.target):HarmonicAt Z z ∧
      (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Function.Injective (fderiv ℝ Z z) :=
    physical_geometry_of_harmonic_immersion_chart e spec hz
  rcases tar with entire|disk
  · have ontoE:Function.Surjective e.symm:=fun w=>⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀ z,HarmonicAt (X ∘ (F ∘ e.symm)) z:=by
      have common:X ∘ (F ∘ e.symm)=Z:=funext position_eq
      rw [common]
      exact fun z=>(geometry z (entire ▸ mem_univ _)).1
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T positive harm
    let p:M:=Classical.choice (inferInstance : Nonempty M)
    exact ⟨T (X p),positive p,fun y=>flat y p⟩
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→M:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,ℂ)) (P := M) (D.isLocalDiffeomorph w) (loc (D w))
    have away (p:M) : X p≠0:=by
      intro eq
      have h : 0<T (X p):=positive p
      rw [eq,map_zero] at h
      exact lt_irrefl _ h
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z (disk ▸ hz)).1 j)).contDiffAt)
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    exact False.elim (actual_halfstable_surface_has_no_conformal_disk_cover X
      sx away g rad complete actual form half stable
      P lp cp Z (fun w=>position_eq w) zs (fun z hz=>(geometry z (dom z hz)).1)
      (fun z hz=>(geometry z (dom z hz)).2.1) (fun z hz=>(geometry z (dom z hz)).2.2))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_complete_halfstable_minimal_immersion_has_constant_height
