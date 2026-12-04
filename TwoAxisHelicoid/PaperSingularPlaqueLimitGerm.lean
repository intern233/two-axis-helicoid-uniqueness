import TwoAxisHelicoid.PaperPhysicalPlaqueFirstDerivatives
import TwoAxisHelicoid.PaperMinimalSurfaceContactGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

theorem physicalPlaqueGraph_classical_data (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (orth:∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y) {v:ℂ→ℝ} {w:ℂ} (sv:ContDiffAt ℝ ∞ v w)
    (mv:MinimalGraphEquation v w) (o:E3) :
    let F:=physicalPlaqueGraph T v o
    ContDiffAt ℝ 2 F w ∧ Injective (fderiv ℝ F w) ∧ coordinateMeanCurvature F w=0 := by
  have sg:=(euclideanGraph_contDiffAt sv)
  have der:=T.hasFDerivAt.comp w (sg.differentiableAt (by simp)).hasFDerivAt
  have sm:=T.contDiff.contDiffAt.comp w sg
  refine ⟨(sm.add contDiffAt_const).of_le (by norm_num),?_,?_⟩
  · have h:fderiv ℝ (physicalPlaqueGraph T v o) w=
        T.toContinuousLinearMap.comp (fderiv ℝ (euclideanGraph v) w) := (der.add_const (WithLp.ofLp o)).fderiv
    rw [h]
    exact T.injective.comp (euclideanGraph_immersion (sv.differentiableAt (by simp)))
  · have zm:=coordinate_minimal_linear_similarity T (k:=1) (fun x y=>by simpa using orth x y)
        ((euclideanGraph_zero_mean_curvature_iff (sv.of_le (by norm_num))).mpr mv)
    change coordinateMeanCurvature (fun z=>(T ∘ euclideanGraph v) z+WithLp.ofLp o) w=0
    simpa only [one_smul,sub_neg_eq_add] using
      coordinate_minimal_dilation_translation (a:=(1:ℝ)) one_ne_zero (-WithLp.ofLp o) zm

/-- The local limiting physical image of singular plaques of uniform radius
coincides with the raw plaque through the limiting center. The limit is
proved classically minimal before applying the contact theorem. -/
theorem classical_moving_plaque_limit_has_original_germ {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {b:ℕ→E3} {o:E3} (bc:Tendsto b atTop (𝓝 o)) {r:ℕ→ℝ} {d R:ℝ} (dp:0<d) (rp:0<R)
    (lo:∀ n,d≤r n) (P:∀ n,RawSingularCenteredGraph A (b n) (r n)) (Q:RawSingularCenteredGraph A o R)
    {T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} (orth:∀ x y,T x ⬝ᵥ T y=x ⬝ᵥ y)
    (ft:Tendsto (fun n=>(P n).frame.toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap))
    {v:ℂ→ℝ} (v0:v 0=0) (hu:TendstoUniformlyOn (fun n=>(P n).height) v atTop (ball 0 d))
    (hd:TendstoUniformlyOn (fun n=>fderiv ℝ (P n).height) (fderiv ℝ v) atTop (ball 0 d))
    (cl:∀ z∈ball (0:ℂ) d,ContDiffAt ℝ ∞ v z ∧ MinimalGraphEquation v z) :
    Filter.map (physicalPlaqueGraph T v o) (𝓝 0)=Filter.map Q.position (𝓝 0) := by
  let F:=physicalPlaqueGraph T v o
  let H:=Q.patch (le_refl R)
  let D (n:ℕ):= (P n).patch (lo n)
  have data (z:ℂ) (hz:z∈ball (0:ℂ) d):=physicalPlaqueGraph_classical_data T orth (cl z hz).1 (cl z hz).2 o
  have inc n:=ball_subset_ball (x:=(0:ℂ)) (lo n)
  have dc:=physical_plaque_differentials_converge P orth ft inc hd (fun z h=>(cl z h).1.differentiableAt (by simp)) o
  have cc (z:ℂ) (hz:z∈ball (0:ℂ) d):Tendsto (fun n=>(D n).toFun z) atTop (𝓝 (F z)):=by
    have height:Tendsto (fun n=>euclideanGraph (P n).height z) atTop (𝓝 (euclideanGraph v z)):=by
      apply tendsto_pi_nhds.mpr
      intro j
      fin_cases j
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hu.tendsto_at hz
    exact (physical_frame_apply_tendsto ft height).add ((surfaceCartesianEquiv.continuous.tendsto _).comp bc)
  have stat:TendstoLocallyUniformlyOn (fun _:ℕ=>fderiv ℝ H.toFun) (fderiv ℝ H.toFun) atTop (ball (0:ℂ) R):=by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    exact fun _ ep=>Eventually.of_forall (fun _ _ _=>by simpa only [dist_self] using ep)
  have zU:=ball_mem_nhds (0:ℂ) dp
  have zV:=ball_mem_nhds (0:ℂ) rp
  apply classical_minimal_disks_tangent_contacts_equal_germ
    (Filter.eventually_of_mem zU data)
    (Filter.eventually_of_mem zV (fun w h=>⟨H.smoothAt w h,H.immersive w h,H.minimal w h⟩))
  · change F 0=Q.position 0
    simp only [F,physicalPlaqueGraph,Q.position_zero,euclideanGraph,v0,zero_re,zero_im]
    simp
  · apply Filter.eventually_of_mem (Filter.prod_mem_prod zU zV)
    intro ⟨z,w⟩ h eq
    exact raw_patch_limits_have_equal_tangents_at_contact finer regular D (fun _:ℕ=>H)
      isOpen_ball isOpen_ball (fun t ht=>(data t ht).1.of_le (by norm_num)) (fun t ht=>(H.smoothAt t ht).of_le (by norm_num))
      dc stat h.1 h.2 (cc z h.1) tendsto_const_nhds eq (data _ h.1).2.1 (H.immersive _ h.2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.classical_moving_plaque_limit_has_original_germ
