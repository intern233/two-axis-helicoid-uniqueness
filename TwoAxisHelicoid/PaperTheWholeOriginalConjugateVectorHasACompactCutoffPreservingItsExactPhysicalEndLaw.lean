import TwoAxisHelicoid.PaperAnActualMaterialAxialConjugateHasABoundedOnCompactSetsGlobalCutoff
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Matrix InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Replace arbitrary material values on one enlarged compact core by
zero. The new vector is bounded on each spatial ball, equals the true
companion on the exterior, and satisfies the original conormal identity
there with exactly the same normal and arbitrary differentiable
parametrizations. -/
theorem the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
      ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(T:Set s.carrier)(Z:s.carrier→Fin 3→ℝ)(D:ℝ),0<D ∧ K⊆T ∧ IsCompact T ∧
      T=X ⁻¹' closedBall (0:E3) D ∧ (∀q,D≤‖X q‖→Z q=Y q) ∧
      (∀C:ℝ,∃B:ℝ,∀q,‖X q‖≤C→‖coordinateToEuclidean (Z q)‖≤B) ∧
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉T→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Z ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Z ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Z ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∀(m:E3)(B r:ℝ),(∀q,r≤‖X q‖→|inner ℝ m (coordinateToEuclidean (Y q))|≤B*(1+‖X q‖))→
        ∃C:ℝ,0<C ∧ ∀q,|inner ℝ m (coordinateToEuclidean (Z q))|≤C*(1+‖X q‖):=by
  classical
  intro X
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨b,inc⟩:=(core.image emb.continuous).isBounded.subset_closedBall (0:E3)
  let D:=max 0 b+1
  let T:=X ⁻¹' closedBall (0:E3) D
  let Z:=fun q:s.carrier=>if D≤‖X q‖ then Y q else 0
  have dp:0<D:=by dsimp [D];linarith only [le_max_left (0:ℝ) b]
  have bD:b<D:=by dsimp [D];linarith only [le_max_right (0:ℝ) b]
  have kt:K⊆T:=fun q hq=>mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X hq))).trans bD.le)
  have eq(q:s.carrier)(far:D≤‖X q‖):Z q=Y q:=by simp only [Z,far,ite_true]
  have yc(q:s.carrier)(far:D≤‖X q‖):ContinuousAt (coordinateToEuclidean ∘ Y) q:=by
    have off:q∉K:=fun h=>(bD.trans_le far).not_ge (mem_closedBall_zero_iff.mp (inc (mem_image_of_mem X h)))
    let e:=chartAt ℂ q
    have qs:q∈e.source:=mem_chart_source ℂ q
    have d:DifferentiableAt ℝ (s.position ∘ e.symm) (e q):=(s.regular_charts q (e q) (e.map_source qs)).1.differentiableAt (by simp)
    have dy:=(law e.symm (e q) (by rwa [e.left_inv qs]) d).1.continuousAt
    have cy:ContinuousAt Y q:=(dy.comp (e.continuousAt qs)).congr (by
      filter_upwards [e.open_source.mem_nhds qs] with p hp
      simp only [Function.comp_apply,e.left_inv hp])
    exact coordinateToEuclidean.continuous.continuousAt.comp cy
  have bd(C:ℝ):∃B:ℝ,∀q,‖X q‖≤C→‖coordinateToEuclidean (Z q)‖≤B:=by
    let J:=X ⁻¹' closedBall (0:E3) C ∩ {q:s.carrier|D≤‖X q‖}
    have compact:IsCompact J:=(emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const emb.continuous.norm)
    have c:ContinuousOn (coordinateToEuclidean ∘ Y) J:=fun q h=>(yc q h.2).continuousWithinAt
    obtain ⟨B,hh⟩:=(compact.image_of_continuousOn c).isBounded.subset_closedBall (0:E3)
    refine ⟨max 0 B,?_⟩
    intro q hq
    by_cases hr:D≤‖X q‖
    · have qt:q∈J:=⟨mem_closedBall_zero_iff.mpr hq,hr⟩
      rw [eq q hr]
      exact (mem_closedBall_zero_iff.mp (hh (mem_image_of_mem (coordinateToEuclidean ∘ Y) qt))).trans (le_max_right _ _)
    · simpa only [Z,hr,ite_false,map_zero,norm_zero] using le_max_left (0:ℝ) B
  refine ⟨T,Z,D,dp,kt,emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _),rfl,eq,bd,?_,?_⟩
  · intro p u off xd
    have far:D<‖X (p u)‖:=lt_of_not_ge (fun h=>off (mem_closedBall_zero_iff.mpr h))
    have ct:ContinuousAt (fun z=>‖X (p z)‖) u:=(coordinateToEuclidean.continuous.continuousAt.comp xd.continuousAt).norm
    have same:Z ∘ p=ᶠ[𝓝 u] Y ∘ p:=(ct.eventually (Ioi_mem_nhds far)).mono (fun z hz=>eq (p z) hz.le)
    obtain ⟨yd,forms⟩:=law p u (fun h=>off (kt h)) xd
    exact ⟨yd.congr_of_eventuallyEq same,fun v=>by rw [same.fderiv_eq (𝕜:=ℝ)];exact forms v⟩
  · intro m B r upper
    obtain ⟨L,low⟩:=bd (max r D)
    let C:=max (max B (‖m‖*L)) 1
    have cp:0<C:=zero_lt_one.trans_le (le_max_right _ _)
    have cB:B≤C:=(le_max_left _ _).trans (le_max_left _ _)
    have cL:‖m‖*L≤C:=(le_max_right _ _).trans (le_max_left _ _)
    refine ⟨C,cp,?_⟩
    intro q
    by_cases far:max r D≤‖X q‖
    · rw [eq q ((le_max_right _ _).trans far)]
      exact (upper q ((le_max_left _ _).trans far)).trans (mul_le_mul_of_nonneg_right cB (by positivity))
    · have bq:=low q (le_of_not_ge far)
      have cs:=abs_real_inner_le_norm m (coordinateToEuclidean (Z q))
      exact ((cs.trans (mul_le_mul_of_nonneg_left bq (norm_nonneg _))).trans cL).trans (by nlinarith only [mul_nonneg cp.le (norm_nonneg (X q))])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
