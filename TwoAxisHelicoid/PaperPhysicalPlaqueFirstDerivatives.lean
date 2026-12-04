import TwoAxisHelicoid.PaperClassicalSingularPlaqueLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff
private def verticalLine : ℝ→L[ℝ](Fin 3→ℝ):=(ContinuousLinearMap.id ℝ ℝ).smulRight ![0,0,1]
private def planeInclusion : ℂ→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.pi ![reCLM,imCLM,0]
private def graphFirstDerivative (D:ℂ→L[ℝ]ℝ):ℂ→L[ℝ](Fin 3→ℝ):=planeInclusion+verticalLine.comp D

private theorem graphFirstDerivative_continuous : Continuous graphFirstDerivative:=
  continuous_const.add (continuous_const.clm_comp continuous_id)

private theorem graphFirstDerivative_eq {u:ℂ→ℝ} {z:ℂ} (d:DifferentiableAt ℝ u z):
    fderiv ℝ (euclideanGraph u) z=graphFirstDerivative (fderiv ℝ u z):=by
  apply ContinuousLinearMap.ext
  intro v
  rw [euclideanGraph_fderiv d v]
  funext j
  fin_cases j <;> simp [graphFirstDerivative,planeInclusion,verticalLine]

def physicalPlaqueGraph (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o:E3) (z:ℂ):Fin 3→ℝ:=
  T (euclideanGraph v z)+WithLp.ofLp o

theorem physicalPlaqueGraph_jet (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)) (v:ℂ→ℝ) (o:E3)
    {z:ℂ} (dv:DifferentiableAt ℝ v z):fderiv ℝ (physicalPlaqueGraph T v o) z=
      T.toContinuousLinearMap.comp (graphFirstDerivative (fderiv ℝ v z)) := by
  have diff:DifferentiableAt ℝ (euclideanGraph v) z:=by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j
    · exact reCLM.differentiableAt
    · exact imCLM.differentiableAt
    · exact dv
  have h:=(T.hasFDerivAt.comp z diff.hasFDerivAt).add_const (WithLp.ofLp o)
  exact h.fderiv.trans (congrArg T.toContinuousLinearMap.comp (graphFirstDerivative_eq dv))

/-- The differentials of the actual moving graphs converge locally
uniformly in physical space, allowing both the heights and frames to vary. -/
theorem physical_plaque_differentials_converge {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    {S L:Set E3} {A:BlowdownRegularAtlas s a l S L} {b:ℕ→E3} {r:ℕ→ℝ}
    (P:∀n,RawSingularCenteredGraph A (b n) (r n)) {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    (orth:∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y)
    (frames:Tendsto (fun n=>(P n).frame.toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap))
    {v:ℂ→ℝ} {U:Set ℂ} (inDisk:∀ n,U⊆ball (0:ℂ) (r n))
    (hd:TendstoUniformlyOn (fun n=>fderiv ℝ (P n).height) (fderiv ℝ v) atTop U)
    (sm:∀ z∈U,DifferentiableAt ℝ v z) (o:E3) :
    TendstoLocallyUniformlyOn (fun n=>fderiv ℝ (P n).position)
      (fderiv ℝ (physicalPlaqueGraph T v o)) atTop U := by
  let X:=((Fin 3→ℝ)→L[ℝ](Fin 3→ℝ))
  let E:Type:=ℂ→L[ℝ]ℝ
  let H (p:X×E):=p.1.comp (graphFirstDerivative p.2)
  have ch:Continuous H:=continuous_fst.clm_comp (graphFirstDerivative_continuous.comp continuous_snd)
  obtain ⟨B,_,bound⟩:=uniform_cartesian_orthogonal_bounds
  let K:=(closedBall (0:X) B) ×ˢ (closedBall (0:E) (1/100))
  have ck:IsCompact K:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have fc:TendstoUniformlyOn (fun n (_:ℂ)=>(P n).frame.toContinuousLinearMap) (fun _=>T.toContinuousLinearMap) atTop U:=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendsto_nhds.mp frames ε ep] with n hn
    exact fun _ _=>(dist_comm _ _).trans_lt hn
  have lim:=fc.tendstoLocallyUniformlyOn.prodMk hd.tendstoLocallyUniformlyOn
  have maps (n:ℕ) (z:ℂ) (h:z∈U):((P n).frame.toContinuousLinearMap,fderiv ℝ (P n).height z)∈K:=
    ⟨mem_closedBall_zero_iff.mpr ((bound _ (P n).orthogonal).1),mem_closedBall_zero_iff.mpr ((P n).slope z (inDisk n h))⟩
  have tgt (z:ℂ) (h:z∈U):(T.toContinuousLinearMap,fderiv ℝ v z)∈K:=
    ⟨mem_closedBall_zero_iff.mpr ((bound _ orth).1),mem_closedBall_zero_iff.mpr
      (le_of_tendsto (hd.tendsto_at h).norm (Eventually.of_forall (fun n=>(P n).slope z (inDisk n h))))⟩
  have res:=(ck.uniformContinuousOn_of_continuous ch.continuousOn).comp_tendstoLocallyUniformlyOn lim tgt (Eventually.of_forall maps)
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε ep z hz
  obtain ⟨V,Vnh,hV⟩:=Metric.tendstoLocallyUniformlyOn_iff.mp res ε ep z hz
  refine ⟨V∩U,inter_mem Vnh self_mem_nhdsWithin,?_⟩
  filter_upwards [hV] with n hn
  intro w hw
  have a:=physicalPlaqueGraph_jet (P n).frame (P n).height (b n) (((P n).graphData w (inDisk n hw.2)).1.differentiableAt (by simp))
  have b':=physicalPlaqueGraph_jet T v o (sm w hw.2)
  rw [b',show fderiv ℝ (P n).position w=_ from a]
  exact hn w hw.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_plaque_differentials_converge
