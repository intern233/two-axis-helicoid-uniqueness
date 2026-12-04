import TwoAxisHelicoid.PaperRealSurfaceDomainMotion
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [IsManifold Rp ∞ Y]

/-- Each proper compact subset can be displaced off a closed discrete set
with dense connected complement. The displacement is a genuine smooth
ambient diffeomorphism, even when the discrete set is infinite. -/
theorem raw_compact_core_avoids_discrete (D : Set Y) (cd : IsClosed D) (dd : IsDiscrete D)
    (dc : Dense Dᶜ) (connected : IsPreconnected Dᶜ)
    (K : Set Y) (ck : IsCompact K) (nonfull : Kᶜ.Nonempty) :
    ∃ H : Y ≃ₘ^∞⟮Rp,Rp⟯ Y, ∀ z ∈ K, H z ∉ D := by
  classical
  have inductionStep (F : Finset Y) : ∀ K : Set Y, IsCompact K → Kᶜ.Nonempty →
      K ∩ D ⊆ (F : Set Y) → ∃ H : Y ≃ₘ^∞⟮Rp,Rp⟯ Y, ∀ z ∈ K, H z ∉ D := by
    induction F using Finset.induction_on with
    | empty =>
      intro K _ _ bound
      exact ⟨Diffeomorph.refl Rp Y ∞,fun z k d => (Finset.notMem_empty z) (bound ⟨k,d⟩)⟩
    | @insert p F _ ih =>
      intro K compact exterior bound
      by_cases bad : p ∈ K ∩ D
      · let U := (D \ {p})ᶜ
        have openU : IsOpen U := (isClosed_of_subset_discrete_closed sdiff_subset dd cd).isOpen_compl
        have inner : Dᶜ ⊆ U := fun _ h d => h d.1
        have preU : IsPreconnected U := connected.subset_closure inner (fun z _ => dc z)
        obtain ⟨q,qoutside,qregular⟩ := dc.inter_open_nonempty _ compact.isClosed.isOpen_compl exterior
        have pU : p ∈ U := fun d => d.2 rfl
        obtain ⟨H,T,_,tU,move,fix⟩ := raw_connected_domain_moves_points U openU preU pU (inner qregular)
        let K' := H.symm '' K
        have cK' : IsCompact K' := compact.image H.symm.continuous
        have mem' (z : Y) : z ∈ K' ↔ H z ∈ K := by
          constructor
          · rintro ⟨y,hy,rfl⟩
            simpa using hy
          · intro hy
            exact ⟨H z,hy,H.symm_apply_apply z⟩
        have pfree : p ∉ K' := fun k => qoutside (move ▸ (mem' p).mp k)
        have next : K' ∩ D ⊆ (F : Set Y) := by
          intro z hz
          have zp : z ≠ p := fun eq => pfree (eq ▸ hz.1)
          have outsideT : z ∉ T := fun t => tU t ⟨hz.2,zp⟩
          have zk : H z ∈ K := (mem' z).mp hz.1
          rw [fix z outsideT] at zk
          exact (Finset.mem_insert.mp (bound ⟨zk,hz.2⟩)).resolve_left zp
        obtain ⟨J,jgood⟩ := ih K' cK' ⟨p,pfree⟩ next
        exact ⟨H.symm.trans J,fun z hz => jgood _ ⟨z,hz,rfl⟩⟩
      · apply ih K compact exterior
        intro z hz
        exact (Finset.mem_insert.mp (bound hz)).resolve_left (fun eq => bad (eq ▸ hz))
  have finite := (ck.inter_right cd).finite (dd.mono inter_subset_right)
  exact inductionStep finite.toFinset K ck nonfull (fun _ h => finite.mem_toFinset.mpr h)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_compact_core_avoids_discrete

