import TwoAxisHelicoid.PaperEveryFiniteOpenIntervalBetweenTwoOrderedRealBoundarySectionsOfACoverOverASimplyConnectedBaseHasGlobalStrictlyOrderedContinuousHeightsExhaustingEveryInteriorFiber
import TwoAxisHelicoid.PaperTwoThinActualOriginalMaterialTracksOverOneRegularPhysicalRadialBaseSegmentCarryOneConstantSignedExactFiniteOpenRankAllAlongTheSegment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
theorem the_entire_finite_open_fiber_between_two_ordered_original_normal_sheets_over_a_simply_connected_domain_is_exhausted_by_global_strictly_ordered_continuous_actual_material_sheets
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1)
    {K:Type*}[TopologicalSpace K][T2Space K][SimplyConnectedSpace K][LocallyPathConnectedSpace K]
    (y:C(K,ℂ))(p q:C(K,s.carrier))(o:K){j:ℕ}:
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let H:=fun w:s.carrier=>inner ℝ (X w) m
    let P:=concentrationPlaneProjection unit
    let J:=concentrationPlaneInclusion unit
    let E:=fun k:K=>{h:ℝ|h∈Ioo (H (p k)) (H (q k)) ∧ J (y k)+h • m∈range X}
    (∀k,H (p k)<H (q k) ∧ P (X (p k))=y k ∧ P (X (q k))=y k) →
    (∀k:K,∀h∈Icc (H (p k)) (H (q k)),∀w:s.carrier,J (y k)+h • m=X w → inner ℝ m (N (coordinateToEuclidean (s.position w)))≠0) →
    (E o).Finite → Nat.card (E o)=j →
    ∃G:Fin j→C(K,s.carrier),(∀i k,P (X (G i k))=y k ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G i k))))≠0) ∧
      (∀k,StrictMono (fun i=>H (G i k))) ∧ ∀k,range (fun i=>H (G i k))=E k:=by
  classical
  intro X H P J E data all finite card
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  let f:=fun (b:C(K,s.carrier))=>(⟨fun t=>H (b t),(emb.continuous.comp b.continuous).inner continuous_const⟩:C(K,ℝ))
  have ident(v:E3):J (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have sp(v:s.carrier):J (P (X v))+H v • m=X v:=by rw [ident];change X v-H v • m+H v • m=_;abel
  have lh(k:K):J (y k)+f p k • m∈range X:=⟨p k,by rw [←(data k).2.1];exact (sp _).symm⟩
  have rh(k:K):J (y k)+f q k • m∈range X:=⟨q k,by rw [←(data k).2.2];exact (sp _).symm⟩
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨_,cover,_⟩:=physical_normal_strip_finite_cover (Ω:=univ) isOpen_univ J (fun _=>m) X _ emb J.contDiff.contDiffOn contDiffOn_const nc
    (scaled_original_surface_smooth_normal_chart s orth ap) y.continuous (fun _=>mem_univ _) (f p).continuous (f q).continuous (fun k=>(data k).1) lh rh all
  let A:=fun k:K=>{h:ℝ|h∈Icc (H (p k)) (H (q k)) ∧ J (y k)+h • m∈range X}
  have l(k:K):f p k∈A k:=⟨⟨le_rfl,(data k).1.le⟩,lh k⟩
  have r(k:K):f q k∈A k:=⟨⟨(data k).1.le,le_rfl⟩,rh k⟩
  have openSet(k:K):{h:ℝ|h∈Ioo (f p k) (f q k) ∧ h∈A k}=E k:=by
    ext h
    change (_ ∧ h∈Icc _ _ ∧ _) ↔ _ ∧ _
    exact ⟨fun b=>⟨b.1,b.2.2⟩,fun b=>⟨b.1,⟨b.1.1.le,b.1.2.le⟩,b.2⟩⟩
  obtain ⟨g,mono,exhaust⟩:=a_finite_open_interval_between_two_real_height_sections_of_a_cover_over_a_simply_connected_parameter_space_has_exactly_that_many_strictly_ordered_exhaustive_continuous_height_sections A (f p) (f q) l r o (j:=j) cover (by dsimp only;rw [openSet];exact finite) (by dsimp only;rw [openSet];exact card)
  have exhaustive(k:K):range (fun i=>g i k)=E k:=(exhaust k).trans (openSet k)
  have hit(i:Fin j)(k:K):g i k∈E k:=exhaustive k ▸ mem_range_self i
  choose G coordinates using (fun (i:Fin j)(k:K)=>(hit i k).2)
  have cont(i:Fin j):Continuous (G i):=emb.isEmbedding.continuous_iff.mpr (by
    have c:Continuous (fun k=>J (y k)+g i k • m):=(J.continuous.comp y.continuous).add ((g i).continuous.smul continuous_const)
    exact c.congr (fun k=>(coordinates i k).symm))
  have height(i:Fin j)(k:K):H (G i k)=g i k:=by
    have zero:inner ℝ (J (y k)) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates unit) _).property
    change inner ℝ (X (G i k)) m=_
    rw [coordinates,inner_add_left,zero,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  refine ⟨fun i=>⟨G i,cont i⟩,?_,?_,?_⟩
  · intro i k
    change P (X (G i k))=y k ∧ _
    refine ⟨?_,all k _ ⟨(hit i k).1.1.le,(hit i k).1.2.le⟩ _ (coordinates i k).symm⟩
    rw [coordinates,P.map_add,P.map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties unit).1]
  · intro k i h lt
    change H (G i k)<H (G h k)
    rw [height,height]
    exact mono k lt
  · intro k
    change range (fun i=>H (G i k))=E k
    simpa only [height] using exhaustive k
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_finite_open_fiber_between_two_ordered_original_normal_sheets_over_a_simply_connected_domain_is_exhausted_by_global_strictly_ordered_continuous_actual_material_sheets
