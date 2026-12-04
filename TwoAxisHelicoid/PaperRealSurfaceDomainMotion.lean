import TwoAxisHelicoid.PaperSpinSurfacePointMotions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold Rp ∞ Y]

def rawSmoothSurfaceChart (p:Y):PartialDiffeomorph Rp Rp Y ℂ ∞ where
  toPartialEquiv:=(chartAt ℂ p).toPartialEquiv
  open_source:=(chartAt ℂ p).open_source
  open_target:=(chartAt ℂ p).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

variable [T2Space Y]

/-- All nearby points of an open surface domain can be reached by genuine
ambient diffeomorphisms with compact support inside the prescribed domain. -/
theorem raw_nearby_points_inside (U:Set Y) (op:IsOpen U) (p:Y) (pu:p∈U):
    ∀ᶠ y in 𝓝 p,∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y),IsCompact K ∧ K⊆U ∧ H p=y ∧ ∀ x∉K,H x=x := by
  let c:=rawSmoothSurfaceChart p
  have ps:p∈c.source:=mem_chart_source ℂ p
  have pt:=c.map_source ps
  have ne:c.target ∩ c.symm ⁻¹' U∈𝓝 (c p):=
    inter_mem (c.open_target.mem_nhds pt) ((c.symm.toOpenPartialHomeomorph.continuousAt pt)
      (op.mem_nhds (show c.symm (c p)∈U from (c.left_inv ps).symm ▸ pu)))
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp ne
  let R:=r/2
  have Rpos:0<R:=half_pos rp
  have incl:closedBall (c p) R⊆c.target ∩ c.symm ⁻¹' U:=(closedBall_subset_ball (half_lt_self rp)).trans sub
  have kt:closedBall (c p) R⊆c.target:=fun _ h=>(incl h).1
  obtain ⟨δ,dp,motion⟩:=spin_small_local_translations (c p) Rpos
  let K:=c.symm '' closedBall (c p) R
  have kc:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono kt)
  have ku:K⊆U:=by rintro _ ⟨z,hz,rfl⟩;exact (incl hz).2
  filter_upwards [c.open_source.mem_nhds ps,(c.toOpenPartialHomeomorph.continuousAt ps) (ball_mem_nhds (c p) dp)] with y ys disty
  have hd:dist (c y) (c p)<δ:=disty
  have small:‖c y-c p‖<δ:=by simpa only [dist_eq_norm] using hd
  obtain ⟨f,near,far⟩:=motion (c y-c p) small
  have fixed:∀ z∉closedBall (c p) R,f z=z:=fun z hz=>far z (fun h=>hz (ball_subset_closedBall h))
  let H:=spinExtendChartDiffeomorphism c f (isCompact_closedBall _ _) kt fixed
  refine ⟨H,K,kc,ku,?_,?_⟩
  · change spinChartAct c f p=y
    rw [spinChartAct_in c f ps,near _ (mem_closedBall_self (by positivity : 0≤R/2))]
    exact (congrArg (fun z=>c.symm z) (show c p+(c y-c p)=c y by abel)).trans (c.left_inv ys)
  · intro x off
    change spinChartAct c f x=x
    by_cases xs:x∈c.source
    · have out:c x∉closedBall (c p) R:=fun h=>off ⟨c x,h,c.left_inv xs⟩
      rw [spinChartAct_in c f xs,fixed _ out]
      exact c.left_inv xs
    · exact spinChartAct_out c f xs

/-- The compactly supported smooth diffeomorphism group of a connected
open surface domain acts transitively within that domain. -/
theorem raw_connected_domain_moves_points (U:Set Y) (op:IsOpen U) (conn:IsPreconnected U)
    {x y:Y} (hx:x∈U) (hy:y∈U):SpinCompactMotion U x y:=by
  let :PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp conn
  let P:Set U:={q | SpinCompactMotion U x q.val}
  have loc (q:U):∀ᶠ w:U in 𝓝 q,SpinCompactMotion U q.val w.val:=
    continuous_subtype_val.continuousAt (raw_nearby_points_inside U op q.val q.property)
  have reach:IsOpen P:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    filter_upwards [loc q] with w h using SpinCompactMotion.trans hq h
  have away:IsOpen Pᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    filter_upwards [loc q] with w h using (fun m=>hq (SpinCompactMotion.trans m h.symm))
  have cl:IsClopen P:=⟨isOpen_compl_iff.mp away,reach⟩
  have has: P.Nonempty:=⟨⟨x,hx⟩,SpinCompactMotion.refl x⟩
  have all:= (isClopen_iff.mp cl).resolve_left has.ne_empty
  exact (show (⟨y,hy⟩:U)∈P from all ▸ mem_univ _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_connected_domain_moves_points
