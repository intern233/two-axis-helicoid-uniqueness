import TwoAxisHelicoid.PaperRegularBlowdownTangentClosed
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- The canonical unoriented normal projection varies continuously even
transversely to the leaves of a regular raw blowdown. Convergence is in
the operator norm on ambient three-space. -/
theorem raw_normal_projection_continuous_on_regular_limit {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B) :
    ContinuousOn A.normalProjection (L \ S) := by
  classical
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ep
  by_contra bad
  push Not at bad
  let e (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have epk (k:ℕ):0<e k:=by dsimp [e];positivity
  choose y inside near far using fun k=>bad (e k) (epk k)
  have yl:Tendsto y atTop (𝓝 x):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun k=>(near k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let N:=fun k=>euclideanUnitChartNormal (A.patches (y k) (inside k)).position 0
  let C:=euclideanUnitChartNormal (A.patches x hx).position 0
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have un (k:ℕ):‖N k‖=1:=euclideanUnitChartNormal_unit ((A.patches _ (inside k)).regular _ z0)
  have uc:‖C‖=1:=euclideanUnitChartNormal_unit ((A.patches _ hx).regular _ z0)
  have nx:unorientedNormalProj C=A.normalProjection x:=A.normalProjection_eq_of_patch hx _ z0 (A.patches _ hx).center
  have ny (k:ℕ):unorientedNormalProj (N k)=A.normalProjection (y k):=A.normalProjection_eq_of_patch (inside k) _ z0 (A.patches _ (inside k)).center
  obtain ⟨b,bs,φ,mono,nl⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq' (x:=N)
    ((Filter.Eventually.of_forall fun k=>show N k∈sphere 0 1 from by simpa only [mem_sphere,dist_zero_right] using un k).frequently)
  have ub:‖b‖=1:=by simpa only [mem_sphere,dist_zero_right] using bs
  have pcont:Continuous (fun n:E3=>unorientedNormalProj n) := by
    let U:(E3 →L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] (E3 →L[ℝ] E3):=ContinuousLinearMap.smulRightL ℝ E3 E3
    let V:E3 →L[ℝ] (E3 →L[ℝ] ℝ):=innerSL ℝ
    exact (U.comp V).continuous.clm_apply continuous_id
  have pl:Tendsto (fun k=>A.normalProjection (y (φ k))) atTop (𝓝 (unorientedNormalProj b)) :=
    (pcont.continuousAt.tendsto.comp nl).congr' (.of_forall fun i=>ny _)
  have ort (w:E3) (per:⟪w,b⟫_ℝ=0) : ⟪w,C⟫_ℝ=0 := by
    let u:=fun j=>surfaceCartesianEquiv (w-A.normalProjection (y (φ j)) w)
    have pz:unorientedNormalProj b w=0:=by rw [unorientedNormalProj_apply,real_inner_comm,per,zero_smul]
    have vl:Tendsto u atTop (𝓝 (surfaceCartesianEquiv w)) := by
      have t:=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp ((show Tendsto (fun _:ℕ=>w) atTop (𝓝 w) from tendsto_const_nhds).sub ((show Continuous (fun D:E3 →L[ℝ] E3 => D w) from continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp pl))
      simpa [u,Function.comp_def,pz] using t
    have tang (k:ℕ):u k∈A.tangentPlane (y (φ k)) := by
      rw [A.mem_tangentPlane_iff_normalProjection_zero (inside _)]
      simp only [u,surfaceEuclidean_toCartesian,map_sub,A.normalProjection_idempotent (inside _),sub_self]
    have atx:=raw_regular_blowdown_tangent_graph_sequentially_closed finer A hx (regular x hx.2) (y ∘ φ) (fun j=>inside _)
      (yl.comp mono.tendsto_atTop) u _ vl tang
    have eq:=(A.mem_tangentPlane_iff_normalProjection_zero hx _).mp atx
    rw [surfaceEuclidean_toCartesian,←nx,unorientedNormalProj_apply] at eq
    rw [real_inner_comm]
    exact (smul_eq_zero.mp eq).resolve_right (fun h=>by rw [h,norm_zero] at uc;norm_num at uc)
  let F:ℂ →L[ℝ] E3:=(normalReferencePlane b).subtypeL.comp (normalReferencePlaneCoordinates ub).toContinuousLinearMap
  have inj:Injective F:=Subtype.val_injective.comp (normalReferencePlaneCoordinates ub).injective
  have orth (v:ℂ):⟪F v,b⟫_ℝ=0:=(normalReferencePlane_mem b _).mp ((normalReferencePlaneCoordinates ub) v).property
  have pb:unorientedNormalProj b=A.normalProjection x:=by
    rw [←nx]
    rcases regular_plane_unit_normal_choices inj ub uc orth (fun v=>ort _ (orth v)) with pos|neg
    · rw [pos]
    · rw [neg,unorientedNormalProj_neg]
  rw [pb] at pl
  obtain ⟨i,h⟩:=(Metric.tendsto_nhds.mp pl ε ep).exists
  exact (not_lt_of_ge (far (φ i))) h
end
end TwoAxisHelicoid.Paper
