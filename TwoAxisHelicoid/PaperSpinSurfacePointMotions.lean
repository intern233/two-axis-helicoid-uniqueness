import TwoAxisHelicoid.PaperSpinLocalSurfaceMotions
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
def SpinCompactMotion (U:Set Y) (x y:Y):Prop:=
  ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y),IsCompact K ∧ K⊆U ∧ H x=y ∧ ∀ z∉K,H z=z

namespace SpinCompactMotion
variable {U:Set Y} {x y z:Y}

theorem refl (x:Y):SpinCompactMotion U x x:=
  ⟨Diffeomorph.refl Rp Y ∞,∅,isCompact_empty,empty_subset _,rfl,fun _ _=>rfl⟩

theorem symm (h:SpinCompactMotion U x y):SpinCompactMotion U y x:=by
  obtain ⟨H,K,c,sub,xy,off⟩:=h
  refine ⟨H.symm,K,c,sub,?_,?_⟩
  · rw [←xy,H.symm_apply_apply]
  · intro a ha
    apply H.injective
    exact (H.apply_symm_apply a).trans (off a ha).symm

theorem trans (h:SpinCompactMotion U x y) (k:SpinCompactMotion U y z):SpinCompactMotion U x z:=by
  obtain ⟨H,K,c,sub,xy,ofH⟩:=h
  obtain ⟨J,T,b,t,yz,ofJ⟩:=k
  refine ⟨H.trans J,K∪T,c.union b,union_subset sub t,?_,?_⟩
  · exact (congrArg J xy).trans yz
  · intro a ha
    exact (congrArg J (ofH a (fun w=>ha (Or.inl w)))).trans (ofJ a (fun w=>ha (Or.inr w)))

end SpinCompactMotion
variable [T2Space Y] [IsManifold Cp ω Y]

/-- The compactly supported smooth diffeomorphism group of a connected
open surface domain acts transitively within that domain. -/
theorem spin_connected_domain_moves_points (U:Set Y) (op:IsOpen U) (conn:IsPreconnected U)
    {x y:Y} (hx:x∈U) (hy:y∈U):SpinCompactMotion U x y:=by
  let :PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp conn
  let P:Set U:={q | SpinCompactMotion U x q.val}
  have loc (q:U):∀ᶠ w:U in 𝓝 q,SpinCompactMotion U q.val w.val:=
    continuous_subtype_val.continuousAt (spin_nearby_points_inside U op q.val q.property)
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
#print axioms TwoAxisHelicoid.Paper.spin_connected_domain_moves_points
