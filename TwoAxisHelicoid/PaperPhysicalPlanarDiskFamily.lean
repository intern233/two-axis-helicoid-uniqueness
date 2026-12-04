import TwoAxisHelicoid.PaperFlatGraphSealsMaterialComponent
import TwoAxisHelicoid.PaperRawConcentrationEmbeddedDiskStacks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

def concentrationPlaneInclusion {n:E3} (unit:‖n‖=1):ℂ→L[ℝ]E3:=
  (normalReferencePlane n).subtypeL.comp (normalReferencePlaneCoordinates unit).toContinuousLinearEquiv.toContinuousLinearMap

def concentrationPlaneProjection {n:E3} (unit:‖n‖=1):E3→L[ℝ]ℂ:=
  (normalReferencePlaneCoordinates unit).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (normalReferencePlane n).orthogonalProjectionOnto

theorem concentrationPlaneProjection_properties {n:E3} (unit:‖n‖=1):
    (∀z:ℂ,concentrationPlaneProjection unit (concentrationPlaneInclusion unit z)=z) ∧
    concentrationPlaneProjection unit n=0 ∧ (∀v:E3,‖concentrationPlaneProjection unit v‖≤‖v‖) ∧
    ∀z:ℂ,‖concentrationPlaneInclusion unit z‖=‖z‖:=by
  let E:=normalReferencePlaneCoordinates unit
  refine ⟨?_,?_,?_,fun z=>E.norm_map z⟩
  · intro z
    change E.symm ((normalReferencePlane n).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  · have zero:((normalReferencePlane n).orthogonalProjectionOnto n:E3)=0:=by
      rw [normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self]
    have zz:(normalReferencePlane n).orthogonalProjectionOnto n=0:=Subtype.ext zero
    change E.symm ((normalReferencePlane n).orthogonalProjectionOnto n)=0
    rw [zz,map_zero]
  · intro v
    change ‖E.symm ((normalReferencePlane n).orthogonalProjectionOnto v)‖≤‖v‖
    rw [E.symm.norm_map];exact (normalReferencePlane n).norm_orthogonalProjectionOnto_apply_le v

/-- A finite family of actual, open, pairwise disjoint material disks represented in
one Cartesian plane coordinate. -/
structure PhysicalPlanarDiskFamily {M:Type*} [TopologicalSpace M] (Z:M→E3) (c:E3)
    {n:E3} (unit:‖n‖=1) (r ε:ℝ) (k:ℕ) where
  height:Fin k→ℂ→ℝ
  mark:Fin k→ℂ→M
  continuous:∀q,ContinuousOn (mark q) (ball 0 r)
  openImage:∀q,IsOpen (mark q '' ball (0:ℂ) r)
  disjoint:Pairwise (fun q p=>Disjoint (mark q '' ball (0:ℂ) r) (mark p '' ball (0:ℂ) r))
  short:∀q z,z∈ball (0:ℂ) r→|height q z|<ε
  spatial:∀q z,z∈ball (0:ℂ) r→Z (mark q z)=c+concentrationPlaneInclusion unit z+height q z • n

theorem physical_planar_disk_family_of_actual_graphs {s:PaperSurface} {σ:ℝ} (sp:0<σ)
    {c n:E3} (unit:‖n‖=1) {r ε:ℝ} {k:ℕ} (u:Fin k→ℂ→ℝ) (f:Fin k→ℂ→s.carrier)
    (sm:∀q,ContDiffOn ℝ ∞ (u q) (ball 0 r) ∧ ContinuousOn (f q) (ball 0 r))
    (data:∀z∈ball (0:ℂ) r,StrictMono (fun q=>u q z) ∧ ∀q,|u q z|+‖fderiv ℝ (u q) z‖<ε ∧
      σ • coordinateToEuclidean (s.position (f q z))=c+concentrationPlaneInclusion unit z+u q z • n):
    Nonempty (PhysicalPlanarDiskFamily (fun p=>σ • coordinateToEuclidean (s.position p)) c unit r ε k):=by
  let Z:=fun p:s.carrier=>σ • coordinateToEuclidean (s.position p)
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have amb(q:s.carrier):let e:=chartAt ℂ q;ContDiffAt ℝ ∞ (Z ∘ e.symm) (e q) ∧ Injective (fderiv ℝ (Z ∘ e.symm) (e q)):=by
    obtain ⟨h,j,_⟩:=scaled_original_surface_smooth_normal_chart s orth sp q
    exact ⟨h,j⟩
  let J:=concentrationPlaneInclusion unit
  let P:=concentrationPlaneProjection unit
  obtain ⟨pj,pn,_,_⟩:=concentrationPlaneProjection_properties unit
  have geom(q:Fin k)(z:ℂ)(hz:z∈ball (0:ℂ) r):Z (f q z)=c+J z+u q z • n:=((data _ hz).2 q).2
  have cz:Continuous Z:=(continuous_const_smul σ).comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have sep:=(ordered_normal_disk_sections_are_disjoint_embeddings Z cz unit c u f (fun q=>(sm q).2) (fun z hz=>⟨(data z hz).1,fun q=>geom q z hz⟩)).2
  refine ⟨⟨u,f,fun q=>(sm q).2,?_,sep,fun q z hz=>lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) ((data z hz).2 q).1,geom⟩⟩
  intro q
  apply material_graph_projecting_to_identity_has_open_image amb isOpen_ball (sm q).2 (P:=P) (c:=c)
  · apply ((contDiffOn_const.add J.contDiff.contDiffOn).add ((sm q).1.smul (contDiffOn_const (c:=n)))).congr
    exact geom q
  · intro z hz
    rw [geom q z hz,show c+J z+u q z • n-c=J z+u q z • n by abel,map_add,map_smul]
    change concentrationPlaneProjection unit (J z)+u q z • concentrationPlaneProjection unit n=z
    rw [pj,pn,smul_zero,add_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_planar_disk_family_of_actual_graphs
