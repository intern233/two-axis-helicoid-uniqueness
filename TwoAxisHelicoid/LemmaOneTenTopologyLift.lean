import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Complex.Basic

/-!
# CM II Lemma 1.10, topology T2: lifting the circle through `f` along the level set

CM II, proof of Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`, p. 4):
"`Π⁻¹(∂D_{2s}) ∩ B_{8s}` is a collection of immersed multi-valued graphs over `∂D_{2s}`".
In the parameter plane: `f` restricts to a local homeomorphism from the compact level set
`L ⊆ {‖f‖ = r}` onto the circle `{‖w‖ = r}`, hence to a covering map
(`isLocalHomeomorph_iff_isCoveringMap`), and every path in the circle lifts to `L` from any
point over its start (`IsCoveringMap.existsUnique_continuousMap_lifts`).

* `lemma110_top_level_lift`: lifting a continuous map `c : ℝ → {‖w‖ = r}`, given an open
  partial homeomorphism of `f` at each point of `L` whose source meets `{‖f‖ = r}` only in `L`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Metric

/-- **Lifting the circle through `f` along the level set.** -/
theorem lemma110_top_level_lift {φ : ℂ → ℂ} {L : Set ℂ} {r : ℝ} (compact : IsCompact L)
    (level : ∀ z ∈ L, ‖φ z‖ = r)
    (chart : ∀ z ∈ L, ∃ ψ : OpenPartialHomeomorph ℂ ℂ, z ∈ ψ.source ∧ ⇑ψ = φ ∧
      ∀ w ∈ ψ.source, ‖φ w‖ = r → w ∈ L)
    {c : ℝ → ℂ} (continuousC : Continuous c) (onCircle : ∀ t, ‖c t‖ = r)
    {a : ℝ} {z₀ : ℂ} (start : z₀ ∈ L) (base : φ z₀ = c a) :
    ∃ Γ : ℝ → ℂ, Continuous Γ ∧ Γ a = z₀ ∧ ∀ t, Γ t ∈ L ∧ φ (Γ t) = c t := by
  have memX : ∀ z ∈ L, φ z ∈ sphere (0:ℂ) r := fun z hz =>
    mem_sphere_zero_iff_norm.mpr (level z hz)
  let p : L → sphere (0:ℂ) r := fun z => ⟨φ z, memX z z.2⟩
  have _ : CompactSpace L := isCompact_iff_compactSpace.mp compact
  have continuousOnφ : ContinuousOn φ L := by
    intro z hz
    obtain ⟨ψ, hz', hψ, -⟩ := chart z hz
    rw [← hψ]
    exact (ψ.continuousAt hz').continuousWithinAt
  have continuousP : Continuous p :=
    (continuousOn_iff_continuous_domRestrict.mp continuousOnφ).subtype_mk _
  have localHomeo : IsLocalHomeomorph p := by
    apply IsLocalHomeomorph.mk
    intro x
    obtain ⟨ψ, hx, hψ, back⟩ := chart x x.2
    have choice : ∀ w : sphere (0:ℂ) r, ∃ y : L, (w : ℂ) ∈ ψ.target → (y : ℂ) = ψ.symm w := by
      intro w
      by_cases hw : (w : ℂ) ∈ ψ.target
      · have inL : ψ.symm w ∈ L := by
          apply back _ (ψ.map_target hw)
          rw [← hψ, ψ.right_inv hw]
          exact mem_sphere_zero_iff_norm.mp w.2
        exact ⟨⟨ψ.symm w, inL⟩, fun _ => rfl⟩
      · exact ⟨x, fun h => (hw h).elim⟩
    choose g hg using choice
    have toTarget : ∀ y : L, (y : ℂ) ∈ ψ.source → ((p y : sphere (0:ℂ) r) : ℂ) ∈ ψ.target := by
      intro y hy
      show φ y ∈ ψ.target
      rw [← hψ]
      exact ψ.map_source hy
    have continuousG : ContinuousOn g {w : sphere (0:ℂ) r | (w : ℂ) ∈ ψ.target} := by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      have eq : EqOn (Subtype.val ∘ g) (ψ.symm ∘ Subtype.val)
          {w : sphere (0:ℂ) r | (w : ℂ) ∈ ψ.target} := fun w hw => hg w hw
      exact (ψ.continuousOn_symm.comp continuous_subtype_val.continuousOn
        (fun w hw => hw)).congr eq
    refine ⟨{ toFun := p
              invFun := g
              source := {y : L | (y : ℂ) ∈ ψ.source}
              target := {w : sphere (0:ℂ) r | (w : ℂ) ∈ ψ.target}
              map_source' := fun y hy => toTarget y hy
              map_target' := fun w hw => by
                show (g w : ℂ) ∈ ψ.source
                rw [hg w hw]
                exact ψ.map_target hw
              left_inv' := fun y hy => by
                apply Subtype.ext
                rw [hg (p y) (toTarget y hy)]
                show ψ.symm (φ y) = y
                rw [← hψ]
                exact ψ.left_inv hy
              right_inv' := fun w hw => by
                apply Subtype.ext
                show φ (g w) = w
                rw [hg w hw, ← hψ]
                exact ψ.right_inv hw
              open_source := ψ.open_source.preimage continuous_subtype_val
              open_target := ψ.open_target.preimage continuous_subtype_val
              continuousOn_toFun := continuousP.continuousOn
              continuousOn_invFun := continuousG }, hx, fun _ _ => rfl⟩
  have covering : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp localHomeo
  let f : C(ℝ, sphere (0:ℂ) r) :=
    ⟨fun t => ⟨c t, mem_sphere_zero_iff_norm.mpr (onCircle t)⟩, continuousC.subtype_mk _⟩
  obtain ⟨G, ⟨G0, Glift⟩, -⟩ := covering.existsUnique_continuousMap_lifts f a ⟨z₀, start⟩
    (Subtype.ext base)
  refine ⟨fun t => (G t : ℂ), continuous_subtype_val.comp G.continuous, ?_, fun t => ⟨(G t).2, ?_⟩⟩
  · show (G a : ℂ) = z₀
    rw [G0]
  · exact congrArg (fun k : ℝ → sphere (0:ℂ) r => (k t : ℂ)) Glift

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_level_lift
