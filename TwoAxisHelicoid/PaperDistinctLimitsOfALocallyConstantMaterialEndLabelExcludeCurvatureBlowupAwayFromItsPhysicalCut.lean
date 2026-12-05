import TwoAxisHelicoid.PaperOriginalSingularDiskComponent
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
import Mathlib.Topology.LocallyConstant.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- At a nonzero curvature blowup off the cut, two actual sequences on
the same scales and filter must have the same limiting end-component
label, since the true small blowup disk contains both and misses the cut. -/
theorem two_labels_of_actual_material_samples_at_one_curvature_blowup_off_their_closed_physical_cut_agree
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {C:Set E3}(closed:IsClosed C)(orig:(0:E3)∈C)(scaled:∀ p ∈ C, ∀ t : ℝ, 0 < t → t • p ∈ C)
    {K:Set s.carrier}(ck:IsCompact K)(tag:s.carrier→ℝ)
    (constant:∀p:s.carrier,p∉K→coordinateToEuclidean (s.position p)∉C→tag=ᶠ[𝓝 p] fun _=>tag p)
    {z:E3}(off:z∉C)
    (blow:∀V∈𝓝 z,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀(p q:ℕ→s.carrier),Tendsto (fun i=>X i (p i)) (l:Filter ℕ) (𝓝 z)→Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z)→
    ∀u v:ℝ,Tendsto (fun i=>tag (p i)) (l:Filter ℕ) (𝓝 u)→Tendsto (fun i=>tag (q i)) (l:Filter ℕ) (𝓝 v)→u=v:=by
  intro X p q pc qc u v pu qv
  have nz:z≠0:=fun eq=>off (eq ▸ orig)
  obtain ⟨δ,dp,away⟩:=Metric.isOpen_iff.mp closed.isOpen_compl z off
  let R:=min (δ/2) (‖z‖/2)
  have rp:0<R:=lt_min (half_pos dp) (half_pos (norm_pos_iff.mpr nz))
  have sub:closedBall z R⊆Cᶜ:=(closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self dp))).trans away
  have esc:=raw_compact_region_away_origin_avoids_original_core (s:=s) shr (isCompact_closedBall z R) (fun h=>sub h orig) ck
  obtain ⟨k,kp,_,disk⟩:=raw_singular_samples_in_one_original_disk
  have data:=disk s ap shr z nz blow R rp (min_le_right _ _)
  have near:=ball_mem_nhds z (mul_pos kp rp)
  have eq:(fun i=>tag (p i))=ᶠ[(l:Filter ℕ)] fun i=>tag (q i):=by
    filter_upwards [finer data,finer esc,pc.eventually near,qc.eventually near] with i info no cp cq
    obtain ⟨r,rr,b,_,_,both⟩:=info
    have xe:coordinateToEuclidean ∘ (fun w=>a i • s.position w)=X i:=funext (fun w=>map_smul _ _ _)
    rw [xe] at both
    let W:=connectedComponentIn ((X i) ⁻¹' ball z r) b
    have inner(w:W):X i w.val∈closedBall z R:=ball_subset_closedBall ((ball_subset_ball rr.2.le) (connectedComponentIn_subset ((X i) ⁻¹' ball z r) b w.property))
    have localTag:IsLocallyConstant (fun w:W=>tag w.val):=by
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro w
      have germ:=constant w.val (no _ (inner w)) (fun h=>sub (inner w) (scaled _ h _ (ap i)))
      have ev:∀ᶠ y:W in 𝓝 w,tag y.val=tag w.val:=continuous_subtype_val.continuousAt.tendsto.eventually germ
      obtain ⟨G,gg,og,wg⟩:=_root_.mem_nhds_iff.mp ev
      exact ⟨G,og,wg,gg⟩
    let _ : PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    exact localTag.apply_eq_of_preconnectedSpace ⟨p i,both _ cp⟩ ⟨q i,both _ cq⟩
  exact tendsto_nhds_unique (pu.congr' eq) qv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_labels_of_actual_material_samples_at_one_curvature_blowup_off_their_closed_physical_cut_agree
