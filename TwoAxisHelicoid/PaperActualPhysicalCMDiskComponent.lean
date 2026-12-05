import TwoAxisHelicoid.PaperActualPhysicalDiskCMChartData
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

/-- Physical radius sufficient for the compactness and local properness
terms in CM IV Lemma II.2.1, with the Cartesian coordinate norm conversion. -/
def cmPhysicalDiskWindow (K R:ℝ):ℝ:=
  cm4LemmaII21Radius K R + ‖coordinateToEuclidean‖*(2*cm4LemmaII21StabRadius R)+1

/-- Compactness on one spatial ball and curvature control on intrinsic
paths imply uniform curvature on the entire spatial component. -/
theorem actual_physical_cm_disk_component
    (Z:ℂ→E3)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1){K R:ℝ}(kp:0<K)(rp:0<R)
    (compact:IsCompact {q:cm1OpenDisk 1|dist (Z q) (Z p)≤cmPhysicalDiskWindow K R})
    (cur:∀q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (cm4LemmaII21Radius K R+1) →
      surfaceCurvatureScale (physicalDiskCartesian Z) q≤K):
    ∀q∈connectedComponentIn ((fun t:cm1OpenDisk 1=>Z t) ⁻¹' ball (Z p) R) p,
      HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (cm4LemmaII21Radius K R) ∧
      surfaceCurvatureScale (physicalDiskCartesian Z) q≤K:=by
  let D:=cm1OpenDisk 1
  let Y:=physicalDiskCartesian Z
  let X:=coordinateToEuclidean ∘ Y
  let R₁:=cm4LemmaII21Radius K R
  let R₂:=2*cm4LemmaII21StabRadius R
  let B:=cmPhysicalDiskWindow K R
  let V: Set D:={q|dist (Z q) (Z p)≤B}
  have r₁:0<R₁:=cm4LemmaII21Radius_pos K rp
  have r₂:0≤R₂:=mul_nonneg (by norm_num) (cm4LemmaII21StabRadius_pos rp).le
  have cover:R₁≤B:=by
    change R₁≤R₁+‖coordinateToEuclidean‖*R₂+1
    linarith [mul_nonneg (norm_nonneg coordinateToEuclidean) r₂]
  have physical:X=(fun q:D=>Z q):=funext fun q=>surfaceEuclidean_toCartesian _
  obtain ⟨g,sm,metric,regular,minimal,_⟩:=actual_conformal_disk_curvature_geometry Z geo
  have smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X:=coordinateToEuclidean.contDiff.contMDiff.comp sm
  have distance(q:D)(near:riemannianEDistOf g p q≤ENNReal.ofReal R₁):dist (Z q) (Z p)≤R₁:=by
    have h:=(isometric_immersion_edist_le_pullback g smooth (fun t v=>metric t v v) p q).trans near
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff r₁.le] at h
    rw [dist_comm];simpa only [physical] using h
  have comp:IsCompact {q:D|riemannianEDistOf g p q≤ENNReal.ofReal R₁}:=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p r₁.le) (fun q near=>(distance q near).trans cover)
  have proper(q:D)(near:riemannianEDistOf g p q≤ENNReal.ofReal R₁):IsClosed (range Y ∩ closedBall (Y q) R₂):=by
    have same:range Y ∩ closedBall (Y q) R₂=(Y '' V) ∩ closedBall (Y q) R₂:=by
      ext t
      constructor
      · rintro ⟨⟨w,rfl⟩,small⟩
        refine ⟨⟨w,?_,rfl⟩,small⟩
        have d:dist (Z w) (Z q)≤ ‖coordinateToEuclidean‖*R₂:=by
          change dist (X w) (X q)≤_ 
          rw [dist_eq_norm]
          change ‖coordinateToEuclidean (Y w)-coordinateToEuclidean (Y q)‖≤_
          rw [←map_sub]
          exact (coordinateToEuclidean.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simpa only [←dist_eq_norm] using mem_closedBall.mp small) (norm_nonneg _))
        change dist (Z w) (Z p)≤R₁+‖coordinateToEuclidean‖*R₂+1
        linarith [dist_triangle (Z w) (Z q) (Z p),distance q near]
      · rintro ⟨⟨w,_,rfl⟩,small⟩
        exact ⟨mem_range_self w,small⟩
    rw [same];exact ((compact.image sm.continuous).inter_right isClosed_closedBall).isClosed
  have path(q:D){r:ℝ}(pos:0<r)(near:riemannianEDistOf g p q<ENNReal.ofReal r):
      HasShortPhysicalPath (fun t:D=>Z t) p q r:=by
    rw [←physical]
    exact has_short_physical_path_of_intrinsic_distance g X smooth (fun t v=>metric t v v) p q pos near
  have bound(q:D)(near:riemannianEDistOf g p q≤ENNReal.ofReal R₁):surfaceCurvatureScale Y q≤K:=
    cur q (path q (by linarith:R₁+1>0) (near.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith:R₁+1>0)).mpr (by linarith))))
  obtain ⟨conformal,N,nc,nu,perp⟩:=actual_physical_disk_cm_chart_data Z geo
  have cy:Topology.IsEmbedding Y:=surfaceCartesianEquiv.toHomeomorph.isEmbedding.comp emb
  have home:D≃ₜℂ:=(Homeomorph.unitBall (E:=ℂ)).symm
  have chord:=cm4_lemma_II_2_1_chord_arc g cy sm metric regular minimal conformal home nc nu perp p kp rp comp proper bound
  intro q hq
  have near:riemannianEDistOf g p q<ENNReal.ofReal R₁:=chord q (by
    change q∈connectedComponentIn (X ⁻¹' ball (X p) R) p
    simpa only [physical] using hq)
  exact ⟨path q r₁ near,bound q near.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_physical_cm_disk_component
