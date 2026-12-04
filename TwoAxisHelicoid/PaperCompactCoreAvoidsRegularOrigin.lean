import TwoAxisHelicoid.PaperCompactCorePointAvoidance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [IsManifold Rp ∞ Y]

/-- A proper compact set can be moved simultaneously off all removable
points and off a possible regular point above the Euclidean origin. -/
theorem raw_compact_core_avoids_extra_point (D : Set Y) (cd : IsClosed D) (dd : IsDiscrete D)
    (dc : Dense Dᶜ) (connected : IsPreconnected Dᶜ) (K : Set Y) (ck : IsCompact K)
    (nonfull : Kᶜ.Nonempty) (p : Y) :
    ∃ H : Y ≃ₘ^∞⟮Rp,Rp⟯ Y, ∀ z ∈ K, H z ∉ D ∧ H z ≠ p := by
  obtain ⟨H,h⟩ := raw_compact_core_avoids_discrete D cd dd dc connected K ck nonfull
  by_cases pd : p ∈ D
  · exact ⟨H,fun z k => ⟨h z k,fun eq => h z k (eq.symm ▸ pd)⟩⟩
  let K' := H '' K
  have compact : IsCompact K' := ck.image H.continuous
  have exterior : K'ᶜ.Nonempty := by
    obtain ⟨y,yo⟩ := nonfull
    exact ⟨H y,fun ⟨z,k,e⟩ => yo (H.injective e ▸ k)⟩
  obtain ⟨q,qo,qd⟩ := dc.inter_open_nonempty _ compact.isClosed.isOpen_compl exterior
  obtain ⟨J,T,_,tD,move,fix⟩ := raw_connected_domain_moves_points Dᶜ cd.isOpen_compl connected pd qd
  refine ⟨H.trans J.symm,?_⟩
  intro z k
  constructor
  · intro d
    change J.symm (H z) ∈ D at d
    have outside : J.symm (H z) ∉ T := fun t => tD t d
    have eq := fix (J.symm (H z)) outside
    rw [J.apply_symm_apply] at eq
    exact h z k (eq.symm ▸ d)
  · intro e
    have jp : H z = J p := (J.apply_symm_apply _).symm.trans (congrArg J e)
    exact qo ⟨z,k,jp.trans move⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_compact_core_avoids_extra_point

