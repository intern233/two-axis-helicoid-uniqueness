import TwoAxisHelicoid.PaperTiltedGraphSequence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

theorem physical_frame_apply_tendsto {ι:Type*} {l:Filter ι} {E F:Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T:ι→E→L[ℝ]F} {B:E→L[ℝ]F} {v:ι→E} {w:E}
    (ht:Tendsto T l (𝓝 B)) (hv:Tendsto v l (𝓝 w)) :
    Tendsto (fun i=>T i (v i)) l (𝓝 (B w)) :=
  (continuous_fst.clm_apply continuous_snd |>.tendsto (B,w)).comp (ht.prodMk_nhds hv)

/-- A subsequence of actual orthogonal frames and their inverses converges
in Cartesian operator norm to an actual orthogonal frame and its inverse. -/
theorem physical_orthogonal_frames_convergent_subsequence
    (T:ℕ→(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (orth:∀ n v w,T n v ⬝ᵥ T n w=v ⬝ᵥ w):
    ∃ (σ:ℕ→ℕ) (B:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)),StrictMono σ ∧
      (∀ v w,B v ⬝ᵥ B w=v ⬝ᵥ w) ∧
      Tendsto (fun n=>(T (σ n)).toContinuousLinearMap) atTop (𝓝 B.toContinuousLinearMap) ∧
      Tendsto (fun n=>(T (σ n)).symm.toContinuousLinearMap) atTop (𝓝 B.symm.toContinuousLinearMap) := by
  obtain ⟨K,_,bd⟩:=uniform_cartesian_orthogonal_bounds
  let D:Type:=((Fin 3→ℝ)→L[ℝ](Fin 3→ℝ))
  let A (n:ℕ): D × D := ((T n).toContinuousLinearMap,(T n).symm.toContinuousLinearMap)
  have inside n:A n∈closedBall 0 K:=by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact bd (T n) (orth n)
  obtain ⟨p,_,σ,seq,lim⟩:=(isCompact_closedBall (0:D×D) K).tendsto_subseq' (x:=A) (Eventually.of_forall inside).frequently
  have f0:=continuous_fst.continuousAt.tendsto.comp lim
  have g0:=continuous_snd.continuousAt.tendsto.comp lim
  have back(v:Fin 3→ℝ):p.2 (p.1 v)=v:=by
    apply tendsto_nhds_unique (physical_frame_apply_tendsto g0 (physical_frame_apply_tendsto f0 (tendsto_const_nhds (x:=v))))
    simpa only [A,Function.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      (tendsto_const_nhds (f:=atTop) (x:=v))
  have forth(v:Fin 3→ℝ):p.1 (p.2 v)=v:=by
    apply tendsto_nhds_unique (physical_frame_apply_tendsto f0 (physical_frame_apply_tendsto g0 (tendsto_const_nhds (x:=v))))
    simpa only [A,Function.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using
      (tendsto_const_nhds (f:=atTop) (x:=v))
  let B:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ):={
    toLinearEquiv:={p.1.toLinearMap with invFun:=p.2, left_inv:=back, right_inv:=forth}
    continuous_toFun:=p.1.continuous
    continuous_invFun:=p.2.continuous }
  refine ⟨σ,B,seq,?_,f0,g0⟩
  intro v w
  have fv:=physical_frame_apply_tendsto f0 (tendsto_const_nhds (x:=v))
  have fw:=physical_frame_apply_tendsto f0 (tendsto_const_nhds (x:=w))
  have cd:Continuous (fun t:(Fin 3→ℝ)×(Fin 3→ℝ)=>t.1 ⬝ᵥ t.2):=by unfold dotProduct;fun_prop
  apply tendsto_nhds_unique ((cd.tendsto _).comp (fv.prodMk_nhds fw))
  exact tendsto_const_nhds.congr (fun n=>(orth (σ n) v w).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_orthogonal_frames_convergent_subsequence
