import TwoAxisHelicoid.PaperEveryCompactSubsetOfAnOriginalSurfaceMissesATrueTopologicalDiskAroundTheAddedPointAndOnlyCountablyManyHeightsCanContainAnyMaterialOpenSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology OnePoint

/-- Both ideal ends of the actual level line meet only at the puncture.
The disk it bounds there contains a full sign component with a genuine
strict mark if the level has empty interior. -/
theorem a_true_proper_level_line_wholly_inside_a_topological_disk_at_infinity_traps_a_whole_strict_positive_or_negative_component_in_that_disk
    {M:Type*}[TopologicalSpace M][T2Space M][LocallyCompactSpace M]
    (h:M→ℝ){c:ℝ}(thin:¬(interior {x:M|h x=c}).Nonempty)
    {V:Set (OnePoint M)}(vo:IsOpen V)(vin:(∞:OnePoint M)∈V)(disk:V≃ₜcomplexUnitDisk)
    (γ:ℝ→M)(em:IsClosedEmbedding γ)(line:∀t,h (γ t)=c)(room:∀t,(γ t:OnePoint M)∈V):
    ∃p:M,(c<h p ∧ connectedComponentIn {q:M|c<h q} p ⊆ OnePoint.some ⁻¹' V) ∨
          (h p<c ∧ connectedComponentIn {q:M|h q<c} p ⊆ OnePoint.some ⁻¹' V):=by
  let e:=onePointRealComplexCircle
  let J:=OnePoint.map γ ∘ e.symm
  have je:IsEmbedding J:=(closed_embedding_onePoint_map em).comp e.symm.isEmbedding
  have fit:range J⊆V:=by
    rintro _ ⟨z,rfl⟩
    change OnePoint.map γ (e.symm z)∈V
    generalize e.symm z=v
    induction v using OnePoint.rec with
    | infty => exact vin
    | coe t => exact room t
  obtain ⟨F,fe,inside,eq⟩:=a_closed_material_circle_in_a_true_open_disk_has_an_exact_schoenflies_filling vo disk J je fit
  let U:=F '' ball (0:ℂ) 1
  let D:=OnePoint.some ⁻¹' U
  have dop:IsOpen D:=(fe.isOpenMap _ isOpen_ball).preimage OnePoint.continuous_coe
  have jut:F ((e (∞:OnePoint ℝ)):ℂ)=(∞:OnePoint M):=by rw [eq];simp [J]
  have nu:(∞:OnePoint M)∉U:=by
    rintro ⟨w,hw,ww⟩
    have same:w=((e (∞:OnePoint ℝ)):ℂ):=fe.injective (ww.trans jut.symm)
    have a:=mem_ball_zero_iff.mp hw
    rw [same,mem_sphere_zero_iff_norm.mp (e (∞:OnePoint ℝ)).property] at a
    exact lt_irrefl _ a
  have ne:D.Nonempty:=by
    have inU:F 0∈U:=⟨0,mem_ball_self zero_lt_one,rfl⟩
    have fin:F 0≠∞:=fun eq=>nu (eq ▸ inU)
    obtain ⟨p,pv⟩:= (show F 0∈range (OnePoint.some:M→OnePoint M) by rw [←OnePoint.compl_infty];exact fin)
    exact ⟨p,show (p:OnePoint M)∈U from pv.symm ▸ inU⟩
  have away:D⊆OnePoint.some ⁻¹' V:=by rintro p ⟨z,_,v⟩;exact inside ⟨z,v⟩
  have inClosed:closure D ⊆ OnePoint.some ⁻¹' (F '' closedBall (0:ℂ) 1):=by
    apply closure_minimal _ (((isCompact_closedBall (0:ℂ) 1).image fe.continuous).isClosed.preimage OnePoint.continuous_coe)
    rintro p ⟨z,hz,eq⟩
    exact ⟨z,ball_subset_closedBall hz,eq⟩
  have edge (p:M)(hp:p∈closure D)(out:p∉D):h p=c:=by
    obtain ⟨w,hw,fw⟩:=inClosed hp
    have nb:w∉ball (0:ℂ) 1:=fun yes=>out ⟨w,yes,fw⟩
    have mag:‖w‖=1:=le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp (fun lt=>nb (mem_ball_zero_iff.mpr lt)))
    let z:sphere (0:ℂ) 1:=⟨w,mem_sphere_zero_iff_norm.mpr mag⟩
    have physical:J z=(p:OnePoint M):=(eq z).symm.trans fw
    change OnePoint.map γ (e.symm z)=(p:OnePoint M) at physical
    generalize e.symm z=v at physical
    induction v using OnePoint.rec with
    | infty => exact ((OnePoint.infty_ne_coe p) physical).elim
    | coe t =>
      have v:γ t=p:=OnePoint.coe_eq_coe.mp physical
      exact v ▸ line t
  have exists_mark:∃p∈D,h p≠c:=by
    by_contra! all
    exact thin (ne.mono (interior_maximal (fun p hp=>all p hp) dop))
  obtain ⟨p,hp,mark⟩:=exists_mark
  have stay (A:Set M)(pa:p∈A)(void:∀x∈A,h x≠c):connectedComponentIn A p⊆ OnePoint.some ⁻¹' V:=by
    let T:=connectedComponentIn A p
    have into:T⊆D:=isPreconnected_connectedComponentIn.subset_of_closure_inter_subset dop ⟨p,mem_connectedComponentIn pa,hp⟩ (by
      rintro q ⟨cl,mem⟩
      by_contra miss
      exact void q (connectedComponentIn_subset _ _ mem) (edge q cl miss))
    exact into.trans away
  rcases lt_or_gt_of_ne mark with neg|pos
  · exact ⟨p,Or.inr ⟨neg,stay _ neg (fun _ hq=>ne_of_lt hq)⟩⟩
  · exact ⟨p,Or.inl ⟨pos,stay _ pos (fun _ hq=>ne_of_gt hq)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_proper_level_line_wholly_inside_a_topological_disk_at_infinity_traps_a_whole_strict_positive_or_negative_component_in_that_disk
