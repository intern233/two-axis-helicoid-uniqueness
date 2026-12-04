import TwoAxisHelicoid.PaperActualOrderedFlatDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped ContDiff RealInnerProductSpace
/-- The physical Cartesian disks furnished by the ordered height sections are pairwise
disjoint embedded disks of the original surface. -/
theorem ordered_normal_disk_sections_are_disjoint_embeddings {M:Type*} [TopologicalSpace M]
    (Z:M→E3) (cz:Continuous Z) {n:E3} (unit:‖n‖=1) (y:E3) {k:ℕ} {r:ℝ}
    (u:Fin k→ℂ→ℝ) (f:Fin k→ℂ→M) (cont:∀q,ContinuousOn (f q) (ball 0 r))
    (eq:let E:=normalReferencePlaneCoordinates unit
        let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
        ∀w∈ball (0:ℂ) r,StrictMono (fun q=>u q w) ∧ ∀q,Z (f q w)=y+J w+u q w • n):
    (∀q,IsEmbedding (fun w:ball (0:ℂ) r=>f q w)) ∧
      Pairwise (fun q p=>Disjoint (f q '' ball 0 r) (f p '' ball 0 r)):=by
  let E:=normalReferencePlaneCoordinates unit
  let J:ℂ→L[ℝ]E3:=(normalReferencePlane n).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let P:E3→L[ℝ]ℂ:=E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (normalReferencePlane n).orthogonalProjectionOnto
  have project(v:E3):J (P v)=v-inner ℝ v n • n:=by
    change (E (E.symm ((normalReferencePlane n).orthogonalProjectionOnto v)):E3)=_
    rw [E.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity]
  have pj(z:ℂ):P (J z)=z:=by
    change E.symm ((normalReferencePlane n).orthogonalProjectionOnto ((E z):E3))=z
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,E.symm_apply_apply]
  have p₀:P n=0:=by
    have j:J (P n)=J 0:=by rw [project,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self,map_zero]
    exact E.injective (Subtype.ext j)
  let base:=fun p:M=>P (Z p-y)
  have cb:Continuous base:=P.continuous.comp (cz.sub continuous_const)
  have coord(q:Fin k)(w:ℂ)(hw:w∈ball (0:ℂ) r):base (f q w)=w:=by
    change P (Z (f q w)-y)=w
    rw [(eq w hw).2]
    have cancel:y+J w+u q w • n-y=J w+u q w • n:=by abel
    rw [cancel,map_add,map_smul,pj,p₀,smul_zero,add_zero]
  constructor
  · intro q
    apply IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.mp (cont q)) cb
    have h:base ∘ (fun w:ball (0:ℂ) r=>f q w)=(Subtype.val:ball (0:ℂ) r→ℂ):=funext (fun w=>coord q w w.property)
    change IsEmbedding (base ∘ (fun w:ball (0:ℂ) r=>f q w))
    rw [h];exact IsEmbedding.subtypeVal
  · intro q p ne
    apply disjoint_left.mpr
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,meet⟩
    have zw:z=w:=by simpa only [coord p z hz,coord q w hw] using congrArg base meet
    subst z
    have hits:=congrArg Z meet
    rw [(eq w hw).2 p,(eq w hw).2 q] at hits
    have zero:(u p w-u q w) • n=0:=by rw [sub_smul,sub_eq_zero];exact add_left_cancel hits
    have nn:n≠0:=norm_pos_iff.mp (unit.symm ▸ zero_lt_one)
    exact ne ((eq w hw).1.injective (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nn))).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ordered_normal_disk_sections_are_disjoint_embeddings
