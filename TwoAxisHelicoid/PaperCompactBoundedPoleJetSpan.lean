import TwoAxisHelicoid.PaperSplitLaurentResidue

/-! Riemann inequality in the upper direction for spin residue jets. A common pole
and a scalar normalized spin coordinate suffice. The family can have any index
set and is not assumed to be closed under addition. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Complex Set Filter
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A chart coefficient on the punctured surface comes from a global holomorphic
one-form there and agrees with the proposed germ at the distinguished point. -/
def IsGlobalPuncturedFormGerm (p : Y) (d : OpenPartialHomeomorph Y ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ a : OpenPartialHomeomorph Y ℂ → ℂ → ℂ,
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y, ∀ z ∈ e.target, e.symm z ≠ p → AnalyticAt ℂ (a e) z) ∧
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y, ∀ f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y,
      ∀ z ∈ (e.symm.trans f).source, e.symm z ≠ p →
        a e z = a f ((e.symm.trans f) z) * deriv (e.symm.trans f) z) ∧
    g =ᶠ[𝓝[≠] (0:ℂ)] a d

/-- The real analytic input is the globality of every product. It forces isotropy
on the entire span and the upper half-dimensional bound. -/
theorem compact_bounded_pole_spin_jet_span
    {p : Y} {d : OpenPartialHomeomorph Y ℂ} (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hp : p ∈ d.source) (center : d p = 0) (n : ℕ) (positive : 0 < n)
    {ι : Type*} (A : ι → ℂ → ℂ) (hol : ∀ s, AnalyticAt ℂ (A s) 0)
    (global : ∀ s t, IsGlobalPuncturedFormGerm p d (fun z => (A s z/z^n) * (A t z/z^n))) :
    let J := fun s => splitLaurentJet n (spinTaylorCoefficient (A s))
    let F := Submodule.span ℂ (Set.range J)
    (∀ z ∈ F, ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) ∧ finrank ℂ F ≤ n ∧
    (n ≤ finrank ℂ F → ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) := by
  let J := fun s => splitLaurentJet n (spinTaylorCoefficient (A s))
  let F := Submodule.span ℂ (Set.range J)
  have pairs (s t : ι) : (J s).2 (J t).1 + (J t).2 (J s).1 = 0 := by
    obtain ⟨a,ha,law,agree⟩ := global s t
    exact compact_curve_single_puncture_residue_zero a ha law hd hp center
      ((product_germ_splitLaurentJet_residue n positive (A s) (A t) (hol s) (hol t)).congr agree)
  let W := SpinJetSide n × Module.Dual ℂ (SpinJetSide n)
  let P := splitLaurentResidueForm (V:=SpinJetSide n)
  have kernel_s (s : ι) : F ≤ LinearMap.ker (P (J s)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact pairs s t
  have kernel_w (w : W) (hw : w ∈ F) : F ≤ LinearMap.ker (P w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact (add_comm _ _).trans (kernel_s s hw)
  have iso : ∀ z ∈ F, ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0 := by
    intro z hz w hw
    exact kernel_w z hz hw
  have dim : finrank ℂ (SpinJetSide n) = n := by simp [SpinJetSide]
  have upper := (splitLaurentJet_finrank_le_half F iso).trans_eq dim
  exact ⟨iso,upper,fun lower => splitLaurentJet_selfOrth_of_half_finrank F iso
    (upper.antisymm lower |>.trans dim.symm)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_bounded_pole_spin_jet_span
