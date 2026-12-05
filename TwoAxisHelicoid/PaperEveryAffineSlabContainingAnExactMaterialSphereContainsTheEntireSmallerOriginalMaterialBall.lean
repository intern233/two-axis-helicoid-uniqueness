import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
import TwoAxisHelicoid.PaperExteriorBallDomains
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- The whole material in a closed physical ball lies in every affine slab
containing its exact material boundary sphere, including at critical radii.
No transversality or connectedness of the ball section is assumed. -/
theorem an_affine_slab_containing_an_exact_original_sphere_contains_the_original_closed_ball
    (s:PaperSurface)(v:E3)(c e R:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    (∀q:s.carrier,‖X q‖=R→|inner ℝ (X q) v-c|≤e)→
    ∀p:s.carrier,‖X p‖≤R→|inner ℝ (X p) v-c|≤e:=by
  intro X rim p pin
  let K:=X ⁻¹' closedBall 0 R
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have ck:IsCompact K:=emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace s.carrier:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,s.topologicalType.surjective.range_eq] using h.image s.topologicalType.continuous)⟩
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  have exterior:∃q:s.carrier,R<‖X q‖:=by
    by_contra! no
    have full:K=univ:=eq_univ_of_forall fun q=>mem_closedBall_zero_iff.mpr (no q)
    exact noncompact_univ _ (full ▸ ck)
  obtain ⟨w,wo⟩:=exterior
  obtain ⟨t,_,tr⟩:=isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ w) emb.continuous.norm.continuousOn ⟨pin,wo.le⟩
  have tk:t∈K:=mem_closedBall_zero_iff.mpr tr.le
  have pk:p∈K:=mem_closedBall_zero_iff.mpr pin
  have edge(q:s.carrier)(qk:q∈K)(out:q∉interior K):‖X q‖=R:=by
    apply le_antisymm (mem_closedBall_zero_iff.mp qk)
    by_contra! hi
    have nb:X ⁻¹' ball 0 R∈𝓝 q:=emb.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hi))
    exact out (mem_interior_iff_mem_nhds.mpr (mem_of_superset nb (preimage_mono ball_subset_closedBall)))
  let H:=innerSL ℝ v
  have ev(q:s.carrier):H (X q)=inner ℝ (X q) v:=by change inner ℝ v (X q)=inner ℝ (X q) v;exact real_inner_comm _ _
  have low(q:s.carrier)(eq:‖X q‖=R):c-e≤H (X q):=by rw [ev];linarith [(abs_le.mp (rim q eq)).1]
  have high(q:s.carrier)(eq:‖X q‖=R):-(c+e)≤(-H) (X q):=by
    change -(c+e)≤ -(H (X q))
    rw [ev]
    linarith [(abs_le.mp (rim q eq)).2]
  have lb:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s H ck ⟨t,tk,low t tr⟩ (fun q qk out=>low q (edge q qk out)) p pk
  have ub:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s (-H) ck ⟨t,tk,high t tr⟩ (fun q qk out=>high q (edge q qk out)) p pk
  change c-e≤H (X p) at lb
  change -(c+e)≤ -(H (X p)) at ub
  rw [ev] at lb ub
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_affine_slab_containing_an_exact_original_sphere_contains_the_original_closed_ball
