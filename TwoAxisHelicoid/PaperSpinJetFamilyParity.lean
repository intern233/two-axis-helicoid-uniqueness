import TwoAxisHelicoid.PaperSplitSpinJetParity
import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension
import Mathlib.Topology.LocallyConstant.Basic

/-! Finite residue-jet criterion for deformation parity. The geometric construction
of suitable residue jets for all compact spin surfaces is a further obligation. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Filter
open scoped Topology ContDiff Manifold

private abbrev JetSide (n : ℕ) := Fin n → ℂ

/-- A local presentation by intersections in a split symmetric space. Each
self-orthogonal subspace F is fixed within its chart. The second isotropic plane L
and the section-to-intersection isomorphism may depend on the parameter. -/
def HasLocalSpinJetPresentation {P : Type*} [TopologicalSpace P] (H : P → Type*)
    [∀ p, AddCommGroup (H p)] [∀ p, Module ℂ (H p)] : Prop :=
  ∀ p : P, ∃ (n : ℕ) (F : Submodule ℂ (JetSide n × Module.Dual ℂ (JetSide n))),
    (∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) ∧
    ∀ᶠ p' in 𝓝 p, ∃ L : Submodule ℂ (JetSide n × Module.Dual ℂ (JetSide n)),
      (∀ z ∈ L, ∀ w ∈ L, z.2 w.1 + w.2 z.1 = 0) ∧
      Function.Bijective (Prod.fst ∘ L.subtype) ∧
      Nonempty (H p' ≃ₗ[ℂ] (F ⊓ L : Submodule ℂ (JetSide n × Module.Dual ℂ (JetSide n))))

theorem spin_jet_family_local_parity {P : Type*} [TopologicalSpace P] (H : P → Type*)
    [∀ p, AddCommGroup (H p)] [∀ p, Module ℂ (H p)]
    (models : HasLocalSpinJetPresentation H) :
    IsLocallyConstant (fun p => finrank ℂ (H p) % 2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨n,F,hF,hs⟩ := models p
  have locally : ∀ᶠ t in 𝓝 p,
      finrank ℂ (H t) % 2 = finrank ℂ (F.map (LinearMap.fst ℂ _ _)) % 2 := by
    filter_upwards [hs] with t ht
    obtain ⟨L,hL,transverse,⟨e⟩⟩ := ht
    rw [e.finrank_eq]
    exact split_spin_jet_transverse_parity F L hF hL transverse
  exact locally.mono fun _ eq => eq.trans locally.self_of_nhds.symm

theorem spin_jet_family_connected_sign {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    (H : P → Type*) [∀ p, AddCommGroup (H p)] [∀ p, Module ℂ (H p)]
    (models : HasLocalSpinJetPresentation H) (p r : P) :
    (-1 : ℝ) ^ (finrank ℂ (H p)) = (-1 : ℝ) ^ (finrank ℂ (H r)) := by
  have eq := IsLocallyConstant.iff_is_const.mp (spin_jet_family_local_parity H models) p r
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (finrank ℂ (H r)), eq]

section Surface
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable (hμ : IsSurfaceSpinSquare E μ)

/-- The sign of the paper's actual H⁰ once its sections are identified with an
intersection in split residue coordinates. The argument allows jumping dimension. -/
theorem surfaceOriginalSpinH0_sign_of_residue_jet_intersection
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F L : Submodule ℂ (V × Module.Dual ℂ V))
    (selfOrth : ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0)
    (isotropic : ∀ z ∈ L, ∀ w ∈ L, z.2 w.1 + w.2 z.1 = 0)
    (transverse : Function.Bijective (Prod.fst ∘ L.subtype))
    (evaluation : surfaceOriginalSpinH0 E μ hμ ≃ₗ[ℂ] (F ⊓ L : Submodule ℂ (V × Module.Dual ℂ V))) :
    (-1 : ℝ) ^ finrank ℂ (surfaceOriginalSpinH0 E μ hμ) =
      (-1 : ℝ) ^ finrank ℂ (F.map (LinearMap.fst ℂ V (Module.Dual ℂ V))) := by
  have h := split_spin_jet_transverse_parity F L selfOrth isotropic transverse
  rw [evaluation.finrank_eq, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (finrank ℂ (F.map (LinearMap.fst ℂ V (Module.Dual ℂ V)))), h]

end Surface
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_jet_family_local_parity
#print axioms TwoAxisHelicoid.Paper.spin_jet_family_connected_sign
#print axioms TwoAxisHelicoid.Paper.surfaceOriginalSpinH0_sign_of_residue_jet_intersection
