import TwoAxisHelicoid.PaperActualMaterialDiskCollarCoordinate
import TwoAxisHelicoid.PaperThinAnnularImageDiameter
import TwoAxisHelicoid.PaperDetachedMaterialCollarUniformEvenAcrossSingularCenter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold
/-- Detachment of a genuine bounded-slope graph already forces a single asymptotic ideal label on its central subdisk, even when its normalized center converges to the singular origin. -/
theorem every_original_graph_in_detached_components_retains_one_ideal_angle
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM) [LocallyConnectedSpace M] [PathConnectedSpace M] (base:M)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {ι:Type*} {a:ι→ℝ} {l:Filter ι} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0)) {A ε:ℝ} (ep:0<A) (small:0<ε):
    ∀ᶠ i in l,∀ (D:ℝ),0<D→ ∀ (f:ℂ→M)(h:ℂ→ℝ)(c n:E3)(unit:‖n‖=1),
      ContinuousOn f (ball (0:ℂ) D) → ContDiffOn ℝ ∞ h (ball (0:ℂ) D) →
      (∀z∈ball (0:ℂ) D,‖fderiv ℝ h z‖≤1 ∧ f z∉connectedComponentIn ((fun w:M=>a i • (w:E3)) ⁻¹' ball 0 A) base ∧
        a i • (f z:E3)=c+concentrationPlaneInclusion unit z+h z • n) →
      ∀z∈closedBall (0:ℂ) (D/4),∀w∈closedBall (0:ℂ) (D/4),dist (d (f z)) (d (f w))<ε:=by
  let H:ℝ→ℝ:=fun δ=>16*Real.pi*4*(Real.pi*((r+δ)^2-r^2))
  have hzero:H 0=0:=by simp [H]
  have app:Tendsto H (𝓝[>] 0) (𝓝 0):=by
    simpa only [hzero] using (show Tendsto H (𝓝[>] 0) (𝓝 (H 0)) from (by fun_prop:Continuous H).continuousAt.continuousWithinAt.tendsto)
  obtain ⟨δ,dp,short⟩:=(show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ ∧ H δ<ε^2 from
    (show ∀ᶠ v:ℝ in 𝓝[>] 0,0<v from self_mem_nhdsWithin).and (app.eventually_lt_const (sq_pos_of_pos small))).exists
  filter_upwards [all_detached_marks_lie_in_arbitrarily_thin_round_collars (Subtype.val:M→E3) continuous_subtype_val base d core target lim a pos shr ep dp] with i tail
  intro D dp f h c n unit cont sm g
  have inside(z:ℂ)(hz:z∈ball (0:ℂ) D):f z∈d.source:= (tail (f z) (g z hz).2.1).1
  obtain ⟨e,dom,fn,regular⟩:=actual_material_graph_collar_coordinate s hs j jp normal hS d hd isOpen_ball f cont
    (fun _ hz=>inside _ hz) (pos i) unit h sm (fun z hz=>(g z hz).1) (fun z hz=>(g z hz).2.2)
  have sub:closedBall (0:ℂ) (D/2)⊆ball 0 D:=closedBall_subset_ball (half_lt_self dp)
  intro z hz w hw
  have bound:=thin_annular_image_half_disk_diameter e (R:=D/2) (K:=4)
    (half_pos dp) (by norm_num) rp.le (show 0<δ from ‹0<δ›) (dom ▸ sub)
    (fun q _ hq=>((regular q (sub (mem_closedBall_zero_iff.mpr hq))).1).of_le (by simp))
    (fun q _ hq=>(regular q (sub (mem_closedBall_zero_iff.mpr hq))).2)
    (fun q hq=>by
      have gq:=g q (sub (ball_subset_closedBall hq))
      have b:=(tail (f q) gq.2.1).2
      rw [fn];exact ⟨b.1.le,b.2⟩)
    (show z∈closedBall (0:ℂ) (D/2/2) by convert hz using 2; ring)
    (show w∈closedBall (0:ℂ) (D/2/2) by convert hw using 2; ring)
  rw [fn] at bound
  exact (sq_lt_sq₀ dist_nonneg small.le).mp (bound.trans_lt short)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_graph_in_detached_components_retains_one_ideal_angle

