import TwoAxisHelicoid.PaperTheTwoStandardSignedTransverseRaysBothCarryCompatibleGenuineLogarithmicSheets
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- At a single true transverse point, every compact interval of axial
heights whose physical intersections are transverse has only finitely
many original material samples. -/
theorem a_bounded_transverse_height_interval_contains_only_finitely_many_original_material_points
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(v:E3)(a:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let K:Set s.carrier:={p|fixedNormalProjection m (X p)=v ∧ |inner ℝ m (X p)|≤a}
    (∀p∈K,inner ℝ m (N p)≠0)→K.Finite:=by
  intro X K regular
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cK:IsClosed K:=(isClosed_eq ((fixedNormalProjection m).continuous.comp emb.continuous) continuous_const).inter (isClosed_le (((innerSL ℝ m).continuous.comp emb.continuous).abs) continuous_const)
  let c:=fun t:ℝ=>v+t • m
  have cc:Continuous c:=continuous_const.add (continuous_id.smul continuous_const)
  have cp:IsCompact K:=by
    apply (emb.isProperMap.isCompact_preimage (isCompact_Icc.image cc)).of_isClosed_subset cK
    intro p hp
    obtain ⟨eq,bound⟩:=hp
    refine ⟨inner ℝ m (X p),abs_le.mp bound,?_⟩
    change v+(inner ℝ m (X p)) • m=X p
    rw [←eq,fixedNormalProjection_apply,projectedTangentVelocity]
    rw [real_inner_comm m (X p)]
    abel
  apply cp.finite
  let Q:=concentrationPlaneProjection mu
  have collapse(y):Q (fixedNormalProjection m y)=Q y:=by
    rw [fixedNormalProjection_apply,projectedTangentVelocity,map_sub,map_smul,show Q m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,sub_zero]
  apply IsDiscrete.of_openPartialHomeomorph (Q ∘ X) (x:=Q v)
  · intro p hp
    change Q (X p)=Q v
    rw [←collapse,hp.1]
  · obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
    intro p hp
    obtain ⟨e,ep,eq⟩:=loc p (regular p hp)
    exact ⟨e,ep,eq.symm⟩

/-- Two true continuous material paths above the same physical
projection keep the order of their initial heights if the first path
is transverse. -/
theorem two_original_lifts_of_the_same_physical_path_preserve_their_initial_strict_height_order
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(a b:C(unitInterval,s.carrier))(reg:∀t,inner ℝ m (N (a t))≠0):
    let X:=coordinateToEuclidean ∘ s.position
    let H:=fun p=>inner ℝ m (X p)
    (∀t,fixedNormalProjection m (X (a t))=fixedNormalProjection m (X (b t)))→H (a 0)<H (b 0)→∀t,H (a t)<H (b t):=by
  intro X H eq seed
  have cH:Continuous H:=(innerSL ℝ m).continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  let diff:=fun t:unitInterval=>H (b t)-H (a t)
  have c:Continuous diff:=(cH.comp b.continuous).sub (cH.comp a.continuous)
  have ne(t):diff t≠0:=by
    intro zero
    have h:H (b t)=H (a t):=sub_eq_zero.mp zero
    have pr:=eq t
    rw [fixedNormalProjection_apply,fixedNormalProjection_apply] at pr
    simp only [projectedTangentVelocity] at pr
    have hx:inner ℝ (X (a t)) m=inner ℝ (X (b t)) m:=by change inner ℝ m (X (b t))=inner ℝ m (X (a t)) at h; rw [real_inner_comm (X (a t)) m,real_inner_comm (X (b t)) m] at h;exact h.symm
    rw [hx] at pr
    have emb:IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
    have same:=emb.injective (sub_left_inj.mp pr)
    have at0:=a_transverse_material_lift_of_the_physical_projection_is_unique s N nc unit orth mu a b reg eq t same 0
    exact seed.ne (congrArg H at0)
  have sign:=(isPreconnected_range c).subset_or_subset (isOpen_Iio (a:=(0:ℝ))) isOpen_Ioi
    (disjoint_left.mpr (fun x (a:x<0) (b:0<x)=>a.not_ge b.le)) (show range diff⊆Iio 0∪Ioi 0 by rintro _ ⟨x,rfl⟩;exact lt_or_gt_of_ne (ne x))
  rcases sign with negative|positive
  · exact False.elim ((sub_pos.mpr seed).not_gt (negative (mem_range_self (0:unitInterval))))
  · exact fun t=>sub_pos.mp (positive (mem_range_self t))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_transverse_height_interval_contains_only_finitely_many_original_material_points
#print axioms TwoAxisHelicoid.Paper.two_original_lifts_of_the_same_physical_path_preserve_their_initial_strict_height_order

