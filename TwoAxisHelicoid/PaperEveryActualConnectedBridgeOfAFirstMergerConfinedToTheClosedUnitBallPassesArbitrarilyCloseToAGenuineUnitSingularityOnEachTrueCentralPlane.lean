import TwoAxisHelicoid.PaperAnyActualMaterialContinuumConnectingTheDesignatedFirstMergerSeedBackToTheCoreMustLeaveTheProjectedDomainOfEveryTransverseSectionContainingThatSeed
import TwoAxisHelicoid.PaperEveryDesignatedFirstMergerSeedHasGenuineLowTransverseMaterialSectionsAcrossAnyCompactRadiallyStarShapedSetOfRegularCentralDirections
import TwoAxisHelicoid.PaperEveryFirstMergerHasAGenuineUnitSingularityOnEveryCentralPlaneWithBothDesignatedMaterialTracesAndTheEntireOpenPerpendicularStripRegularAwayFromTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every preconnected material bridge at the true critical radius passes through
an arbitrarily small neighborhood of an actual unit curvature singularity of the
prescribed central plane. The quantifier over bridges is simultaneous. -/
theorem every_true_material_bridge_joining_the_designated_first_merger_seed_back_to_the_core_in_the_closed_unit_ball_passes_near_a_central_unit_singularity_of_the_same_blowdown
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (p:s.carrier)=>a i • X p
    ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀E:Set s.carrier,IsPreconnected E→core∈E→D.marks.point i∈E→
      (∀q∈E,‖Y i q‖≤1)→∃q∈E,∃v∈D.P,inner ℝ v m=0 ∧ ‖v‖=1 ∧ dist (Y i q) v<ε := by
  classical
  intro X Y ε ep
  let P:=concentrationPlaneProjection flat.1
  let J:=concentrationPlaneInclusion flat.1
  let U:={v:E3|v∈D.P ∧ inner ℝ v m=0 ∧ ‖v‖=1}
  let k:=1-min (1/2:ℝ) (ε^2/4)
  have k0:0≤k:=by have h:=min_le_left (1/2:ℝ) (ε^2/4);dsimp only [k];linarith only [h]
  have k1:k<1:=sub_lt_self _ (lt_min (by norm_num) (by positivity))
  have lower:1-ε^2/4≤k:=sub_le_sub_left (min_le_right _ _) _
  let L:=fun v:U=>(fun z:ℂ=>inner ℝ (J z) (v:E3)) ⁻¹' Iic k
  let H:=closedBall (0:ℂ) 1 ∩ ⋂ v:U,L v
  have hc:IsCompact H:=(isCompact_closedBall (0:ℂ) 1).inter_right (isClosed_iInter (fun v:U=>isClosed_Iic.preimage (J.continuous.inner continuous_const)))
  have radial:∀z∈H,∀u∈Icc (0:ℝ) 1,u • z∈H:=by
    rintro z ⟨small,band⟩ u ⟨un,u1⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_iInter.mpr ?_⟩
    · rw [norm_smul,Real.norm_of_nonneg un]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp small) un).trans ((mul_one u).le.trans u1)
    · intro v
      have vz:inner ℝ (J z) (v:E3)≤k:=mem_iInter.mp band v
      change inner ℝ (J (u • z)) (v:E3)≤k
      rw [map_smul,real_inner_smul_left]
      exact (mul_le_mul_of_nonneg_left vz un).trans (mul_le_of_le_one_left k0 u1)
  obtain ⟨_,bound,_⟩:=each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities D flat
  have clear:∀z∈H,z≠0→J z∉D.P:=by
    rintro z ⟨small,band⟩ nz isSing
    have iz:‖J z‖=‖z‖:=(concentrationPlaneProjection_properties flat.1).2.2.2 z
    have ne:J z≠0:=norm_ne_zero_iff.mp (iz.trans_ne (norm_ne_zero_iff.mpr nz))
    have plane:inner ℝ (J z) m=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
    have one:‖J z‖=1:=(iz.le.trans (mem_closedBall_zero_iff.mp small)).antisymm (bound _ isSing ne plane)
    let v:U:=⟨J z,isSing,plane,one⟩
    have self:inner ℝ (J z) (J z)≤k:=mem_iInter.mp band v
    rw [real_inner_self_eq_norm_sq,one,one_pow] at self
    exact k1.not_ge self
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨r,rp,_,fill⟩:=the_designated_seed_of_every_first_merger_has_uniformly_low_transverse_sections_across_each_compact_radially_star_shaped_regular_central_domain D normal flat
  have forbid:=every_true_continuum_joining_the_designated_first_merger_seed_to_the_core_must_leave_the_projection_domain_of_each_transverse_section_through_that_same_seed D.marks normal flat.1 rp
  filter_upwards [fill H hc radial clear 1 zero_lt_one,forbid.filter_mono D.finer] with i graph escape
  intro E pre coreE seedE confined
  obtain ⟨F,cont,⟨z,zr,same⟩,laws⟩:=graph
  have addB:ball (0:ℂ) r⊆{y|‖y‖≤r} ∪ H:=fun y hy=>Or.inl (mem_ball_zero_iff.mp hy).le
  obtain ⟨q,qe,missing⟩:=escape _ addB F cont (fun w hw=>⟨(laws w hw).1,(laws w hw).2.1⟩)
    ⟨z,addB zr,same⟩ E pre coreE seedE
  let p:=Y i q
  have pq:‖p‖≤1:=confined q qe
  have small:P p∈closedBall 0 1:=mem_closedBall_zero_iff.mpr (((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans pq)
  have bad:¬∀v:U,inner ℝ (J (P p)) (v:E3)≤k:=fun all=>missing (Or.inr ⟨small,mem_iInter.mpr all⟩)
  obtain ⟨v,above⟩:=not_forall.mp bad
  have proj:J (P p)=p-inner ℝ p m • m:=by
    change (((normalReferencePlaneCoordinates flat.1) ((normalReferencePlaneCoordinates flat.1).symm
      ((normalReferencePlane m).orthogonalProjectionOnto p)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection flat.1,fixedNormalProjection_apply]
    rfl
  have ortho:inner ℝ m (v:E3)=0:=(real_inner_comm _ _).trans v.property.2.1
  have cancel:inner ℝ (inner ℝ p m • m) (v:E3)=0:=by rw [real_inner_smul_left,ortho,mul_zero]
  rw [proj,inner_sub_left,cancel,sub_zero] at above
  refine ⟨q,qe,v,v.property.1,v.property.2.1,v.property.2.2,?_⟩
  have sq:=norm_sub_sq_real p (v:E3)
  rw [v.property.2.2,one_pow] at sq
  change dist p (v:E3)<ε
  rw [dist_eq_norm]
  nlinarith only [sq,lower,lt_of_not_ge above,sq_nonneg (‖p‖-1),sq_nonneg (‖p-(v:E3)‖-ε),sq_nonneg ε,
    mul_nonneg (sub_nonneg.mpr pq) (add_nonneg (norm_nonneg p) zero_le_one),norm_nonneg (p-(v:E3)),ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_material_bridge_joining_the_designated_first_merger_seed_back_to_the_core_in_the_closed_unit_ball_passes_near_a_central_unit_singularity_of_the_same_blowdown
