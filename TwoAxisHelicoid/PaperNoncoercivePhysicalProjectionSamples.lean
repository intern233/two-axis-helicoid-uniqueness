import TwoAxisHelicoid.PaperRawHeightCompactification
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology

/-- Failure of coercivity of a complex-valued function on a proper
physical surface gives an actual spatially divergent sequence whose
complex values approach a finite limit, even without continuity on the core. -/
theorem physical_finite_cluster_of_noncoercive_scalar {M:Set E3} (cm:IsClosed M)
    (W:M→ℂ) (bad:¬Tendsto (fun p=>‖W p‖) (cocompact M) atTop) :
    ∃u:ℕ→M,∃b:ℂ,Tendsto (fun n=>‖(u n).val‖) atTop atTop ∧ Tendsto (W ∘ u) atTop (𝓝 b) := by
  classical
  obtain ⟨B,fail⟩:=not_forall.mp (mt Filter.tendsto_atTop.mpr bad)
  have far (R:ℝ) : ∃p:M,R<‖p.val‖ ∧ ‖W p‖<B := by
    by_contra! force
    apply fail
    let K:Set M:=Subtype.val ⁻¹' closedBall (0:E3) R
    have ck:IsCompact K:=cm.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
    filter_upwards [ck.compl_mem_cocompact] with p hp
    exact force p (lt_of_not_ge (fun le=>hp (show p∈K from mem_closedBall_zero_iff.mpr le)))
  choose u ru ub using fun n:ℕ=>far (n:ℝ)
  obtain ⟨b,_,φ,hφ,cv⟩:=(isCompact_closedBall (0:ℂ) B).tendsto_subseq
    (fun n:ℕ=>mem_closedBall_zero_iff.mpr (ub n).le)
  refine ⟨u ∘ φ,b,?_,cv⟩
  exact (tendsto_atTop_mono (fun n=>(ru n).le) tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop

/-- Ordinary Euclidean escape forces the supremum norm of the triple
of actual complex primitives to escape, by projecting to their real parts. -/
theorem complex_physical_vector_escapes {M:Set E3} (Z:M→Fin 3→ℂ)
    (realPart:∀p k,(Z p k).re=p.val k) {u:ℕ→M}
    (esc:Tendsto (fun n=>‖(u n).val‖) atTop atTop) :
    Tendsto (fun n=>‖Z (u n)‖) atTop atTop := by
  let R:(Fin 3→ℂ)→E3:=fun z=>coordinateToEuclidean (fun k=>(z k).re)
  have cR:Continuous R:=(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)).symm.continuous.comp
    (continuous_pi (fun k=>continuous_re.comp (continuous_apply k)))
  have real (p:M):R (Z p)=p.val:=by ext k;exact realPart p k
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨C,bound⟩:=isBounded_iff_forall_norm_le.mp ((isCompact_closedBall (0:Fin 3→ℂ) b).image cR).isBounded
  filter_upwards [esc.eventually_gt_atTop C] with n hn
  by_contra! smaller
  apply hn.not_ge
  exact bound _ ⟨Z (u n),mem_closedBall_zero_iff.mpr smaller.le,real (u n)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_finite_cluster_of_noncoercive_scalar
#print axioms TwoAxisHelicoid.Paper.complex_physical_vector_escapes

