import TwoAxisHelicoid.PaperSpinPoleJetLinearMap
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

/-- The dual entry records every negative Laurent coefficient independently. -/
theorem splitLaurentJet_pole_zero_iff (n : ℕ) (a : ℕ → ℂ) :
    (splitLaurentJet n a).2 = 0 ↔ ∀ i < n, a i = 0 := by
  classical
  constructor
  · intro h i hi
    let j : Fin n := ⟨n-1-i,by omega⟩
    let x : Fin n → ℂ := fun k => if k=j then 1 else 0
    have val := DFunLike.congr_fun h x
    change (∑ k : Fin n, a (n-1-k.val) * x k) = 0 at val
    simpa [x,j,mul_ite,show n-1-(n-1-i)=i by omega] using val
  · intro h
    apply LinearMap.ext
    intro x
    change (∑ k : Fin n, a (n-1-k.val) * x k) = 0
    apply Finset.sum_eq_zero
    intro k _
    rw [h _ (by have := k.isLt; omega),zero_mul]

/-- Taylor divisibility of the pole-cleared analytic germ characterizes vanishing
of the entire principal part. -/
theorem analytic_spin_pole_zero_iff (n : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    (splitLaurentJet n (spinTaylorCoefficient f)).2 = 0 ↔
      ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 (0:ℂ)] fun z=>z^n*g z := by
  rw [splitLaurentJet_pole_zero_iff]
  have coeff : (∀ i < n,spinTaylorCoefficient f i = 0) ↔ (n : ℕ∞) ≤ analyticOrderAt f 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
    apply forall_congr'
    intro i
    have hn : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    simp [spinTaylorCoefficient,hn]
  rw [coeff,natCast_le_analyticOrderAt hf]
  simp [EventuallyEq,sub_zero,smul_eq_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

/-- On global bounded-pole sections, vanishing pole part is equivalent to a
holomorphic scalar coefficient through the puncture, in the same local frame. -/
theorem boundedSpinPolePart_zero_iff (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (s : boundedPoleSpinSections E μ A p d u n) :
    (boundedSpinPoleJetLinear E μ A p d u n nonzero s).2 = 0 ↔
      ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ), s.val (d.symm z) = g z • u (d.symm z) := by
  let f := boundedSpinNumerator E μ A p d u n s
  obtain ⟨hf,rep⟩ := boundedSpinNumerator_spec E μ A p d u n s
  change (splitLaurentJet n (spinTaylorCoefficient f)).2 = 0 ↔ _
  rw [analytic_spin_pole_zero_iff n f hf]
  constructor
  · rintro ⟨g,hg,eg⟩
    refine ⟨g,hg,?_⟩
    filter_upwards [rep,eg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hs ez nz
    change s.val (d.symm z) = (f z/z^n) • u (d.symm z) at hs
    rw [hs,ez,mul_div_cancel_left₀ _ (pow_ne_zero n nz)]
  · rintro ⟨g,hg,eg⟩
    refine ⟨g,hg,?_⟩
    apply boundedSpinNumerator_germ E μ A p d u n nonzero s _ ((analyticAt_id.pow n).mul hg)
    filter_upwards [eg,self_mem_nhdsWithin] with z hz nz
    change s.val (d.symm z) = ((z^n*g z)/z^n) • u (d.symm z)
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero n nz)] using hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.splitLaurentJet_pole_zero_iff
#print axioms TwoAxisHelicoid.Paper.analytic_spin_pole_zero_iff
#print axioms TwoAxisHelicoid.Paper.boundedSpinPolePart_zero_iff
