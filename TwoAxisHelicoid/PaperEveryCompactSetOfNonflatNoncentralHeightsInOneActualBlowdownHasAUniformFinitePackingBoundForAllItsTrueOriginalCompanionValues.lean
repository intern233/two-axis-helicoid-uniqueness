import TwoAxisHelicoid.PaperOnTheCentralPlaneOfEveryGenuineFirstMergerEveryPairOfPrescribedSpatialPointsRealizesTheEntireRealLineOfTrueOriginalCompanionHeightDifferences
import TwoAxisHelicoid.PaperSingleLeafPhysicalConjugateLipschitz
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A compact set at regular single-sheet heights can contain only finitely
many material samples whose vector companion values are mutually separated
by more than the given distance. Its absolute companion location may move. -/
theorem every_compact_physical_set_at_nonflat_noncentral_heights_in_a_genuine_blowdown_has_uniformly_finite_packing_number_for_its_true_original_companion_values
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)
    {E:Set E3}(compact:IsCompact E)(clear:∀v∈E,inner ℝ v m≠0 ∧ ¬IsFlatBlowdownPlane D.atlas m (inner ℝ v m))
    {K:Set s.carrier}{Y R:s.carrier→RawSpatialCoordinates}(kc:IsCompact K)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let W:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (Y p)
    ∃N:ℕ,∀ᶠ i in (D.l:Filter ℕ),∀F:Fin (N+1)→s.carrier,(∀k,X i (F k)∈E)→
      ∃j k:Fin (N+1),j≠k ∧ dist (W i (F j)) (W i (F k))≤ε := by
  classical
  intro X W
  obtain ⟨ν,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have near(v:E):∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,X i p∈ball (v:E3) r→X i q∈ball (v:E3) r→dist (W i p) (W i q)≤ε:=by
    by_cases hit:(v:E3)∈D.L
    · obtain ⟨height,no⟩:=clear _ v.property
      have nz:(v:E3)≠0:=fun z=>height (by rw [z,inner_zero_left])
      have reg:(v:E3)∉D.P:=fun sv=>no (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat v sv nz)
      have single:¬HasDoubleNormalSheets s ν a D.l D.P D.L v:=fun dbl=>no (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nc unit orth flat dbl)
      obtain ⟨ρ,rp,use⟩:=actual_single_leaf_local_companion_lipschitz D.finer D.atlas ⟨hit,reg⟩ nz (D.regular _ reg) (D.hits _ hit) ν nc unit orth single D.marks.shrinks K kc Y R law
      let r:=min ρ (ε/8)
      refine ⟨r,lt_min rp (by positivity),?_⟩
      filter_upwards [use] with i cap p q hp hq
      have psmall:=mem_ball.mp hp
      have qsmall:=mem_ball.mp hq
      have bd:=cap p q (psmall.trans_le (min_le_left _ _)) (qsmall.trans_le (min_le_left _ _))
      change dist (W i p) (W i q)≤2*dist (X i p) (X i q) at bd
      have tri:=dist_triangle_right (X i p) (X i q) (v:E3)
      linarith only [bd,tri,psmall,qsmall,min_le_right ρ (ε/8),ep]
    · obtain ⟨V,nb,empty⟩:=D.outside _ hit
      obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp nb
      exact ⟨r,rp,(empty.filter_mono D.finer).mono fun i miss p _ hp _=>False.elim (miss p (sub hp))⟩
  choose r rp one using near
  let O:=fun v:E=>ball (v:E3) (r v)
  obtain ⟨T,cover⟩:=compact.elim_finite_subcover O (fun _=>isOpen_ball) (fun v hv=>mem_iUnion.mpr ⟨⟨v,hv⟩,mem_ball_self (rp _)⟩)
  refine ⟨T.card,?_⟩
  filter_upwards [T.eventually_all.mpr (fun v _=>one v)] with i good F all
  have locate(k:Fin (T.card+1)):∃v:T,X i (F k)∈O v.val:=by
    obtain ⟨v,hv,vx⟩:=mem_iUnion₂.mp (cover (all k))
    exact ⟨⟨v,hv⟩,vx⟩
  choose cell has using locate
  by_contra! distinct
  have inj:Injective cell:=by
    intro j k eq
    by_contra ne
    exact (distinct j k ne).not_ge (good (cell j).val (cell j).property _ _ (has j) (eq ▸ has k))
  have bd:=Fintype.card_le_of_injective cell inj
  simp only [Fintype.card_fin,Fintype.card_coe] at bd
  omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_physical_set_at_nonflat_noncentral_heights_in_a_genuine_blowdown_has_uniformly_finite_packing_number_for_its_true_original_companion_values
