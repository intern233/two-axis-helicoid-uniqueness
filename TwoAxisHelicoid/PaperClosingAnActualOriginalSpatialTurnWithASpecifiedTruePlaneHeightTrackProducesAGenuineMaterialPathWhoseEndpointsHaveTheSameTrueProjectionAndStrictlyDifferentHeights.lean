import TwoAxisHelicoid.PaperEveryCentralRayOfOneUniformlyBufferedAndAlignedCapturedMacroscopicCMSpiralGivesAGenuineNonzeroReturnInTheTrueNormalFiberWithItsFullIntegerRankControlled
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem an_actual_return_height_track_after_one_original_material_turn_closes_that_turn_by_a_genuine_path_and_preserves_its_true_normal_endpoint_rank
    (s:PaperSurface){a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1){p q:s.carrier}
    (g:C(unitInterval,ℝ)):
    let X:=fun v:s.carrier=>a • coordinateToEuclidean (s.position v)
    let π:=fun z:E3=>z-inner ℝ z m • m
    let B:=fun t:unitInterval=>π (X p)+t.val • (π (X q)-π (X p))
    g 1=inner ℝ (X q) m → (∀t,B t+g t • m∈range X) →
    ∃e:s.carrier,∃δ:Path q e,π (X e)=π (X p) ∧ inner ℝ (X e) m=g 0 ∧
      ∀t:unitInterval,X (δ t)=B (unitInterval.symm t)+g (unitInterval.symm t) • m:=by
  intro X π B finish actual
  have emb:IsClosedEmbedding X:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  choose F agrees using actual
  have bc:Continuous B:=continuous_const.add (continuous_subtype_val.smul continuous_const)
  have fc:Continuous F:=emb.isEmbedding.continuous_iff.mpr ((bc.add (g.continuous.smul continuous_const)).congr fun t=>(agrees t).symm)
  have start:B 0=π (X p):=by simp [B]
  have last:B 1=π (X q):=by simp [B]
  have endPt:F 1=q:=emb.injective (by rw [agrees,last,finish];change (X q-inner ℝ (X q) m • m)+inner ℝ (X q) m • m=X q;abel)
  let δ:Path q (F 0):=⟨⟨fun t=>F (unitInterval.symm t),fc.comp unitInterval.continuous_symm⟩,by simpa only [ContinuousMap.coe_mk,unitInterval.symm_zero] using endPt,by simp only [unitInterval.symm_one]⟩
  have seed:X (F 0)=π (X p)+g 0 • m:=by rw [agrees,start]
  have flat:inner ℝ (π (X p)) m=0:=by
    change inner ℝ (X p-inner ℝ (X p) m • m) m=0
    simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]
  have height:inner ℝ (X (F 0)) m=g 0:=by rw [seed,inner_add_left,flat,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  have same:π (X (F 0))=π (X p):=by change X (F 0)-inner ℝ (X (F 0)) m • m=π (X p);rw [height,seed,add_sub_cancel_right]
  exact ⟨F 0,δ,same,height,fun t=>agrees (unitInterval.symm t)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_return_height_track_after_one_original_material_turn_closes_that_turn_by_a_genuine_path_and_preserves_its_true_normal_endpoint_rank
