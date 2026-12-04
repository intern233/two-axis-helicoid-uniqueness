import TwoAxisHelicoid.PaperPrescribedSpinLaurentGerms

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

/-- Equality of principal parts is exactly divisibility by the clearing power
of the difference of the pole-cleared numerators. -/
theorem splitSpinPoleParts_eq_iff (n : ℕ) (f a : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) :
    (splitLaurentJet n (spinTaylorCoefficient f)).2 = (splitLaurentJet n (spinTaylorCoefficient a)).2 ↔
      ∃ g : ℂ → ℂ,AnalyticAt ℂ g 0 ∧ f-a =ᶠ[𝓝 (0:ℂ)] fun z=>z^n*g z := by
  have coeff : spinTaylorCoefficient (f-a) = spinTaylorCoefficient f - spinTaylorCoefficient a := by
    funext i
    unfold spinTaylorCoefficient
    rw [iteratedDeriv_sub hf.contDiffAt ha.contDiffAt,sub_div]
    rfl
  have split := (splitLaurentJetLinear n).map_sub (spinTaylorCoefficient f) (spinTaylorCoefficient a)
  rw [← analytic_spin_pole_zero_iff n (f-a) (hf.sub ha),coeff]
  rw [show splitLaurentJet n (spinTaylorCoefficient f - spinTaylorCoefficient a) = _ from split]
  exact sub_eq_zero.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

/-- A prescribed Laurent polynomial lies in the geometric principal-part image
if and only if it is realized by an actual global section modulo a holomorphic
local scalar in the very same frame. -/
theorem spinPrincipalRange_iff_prescribed_germ
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) (ell : Module.Dual ℂ (SpinJetSide n)) :
    ell ∈ LinearMap.range (spinLaurentPrincipal (boundedSpinPoleJetLinear E μ A p d u n nonzero)) ↔
      ∃ (s : boundedPoleSpinSections E μ A p d u n) (g : ℂ → ℂ),AnalyticAt ℂ g 0 ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ),s.val (d.symm z) = (spinPrincipalNumerator n ell z/z^n + g z) • u (d.symm z) := by
  let a := spinPrincipalNumerator n ell
  have ha : AnalyticAt ℂ a 0 := spinPolePolynomial_analytic n _ 0
  have pole : (splitLaurentJet n (spinTaylorCoefficient a)).2 = ell := congrArg Prod.snd (spinPrincipalNumerator_split n ell)
  constructor
  · rintro ⟨s,hs⟩
    let f := boundedSpinNumerator E μ A p d u n s
    obtain ⟨hf,hr⟩ := boundedSpinNumerator_spec E μ A p d u n s
    obtain ⟨g,hg,ge⟩ := (splitSpinPoleParts_eq_iff n f a hf ha).1 (hs.trans pole.symm)
    refine ⟨s,g,hg,?_⟩
    filter_upwards [hr,ge.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z rep eq ne
    change f z - a z = z^n*g z at eq
    change s.val (d.symm z) = (f z/z^n) • u (d.symm z) at rep
    have fac := sub_eq_iff_eq_add.mp eq
    rw [rep,fac,add_div,mul_div_cancel_left₀ _ (pow_ne_zero n ne),add_comm]
  · rintro ⟨s,g,hg,rep⟩
    let f := boundedSpinNumerator E μ A p d u n s
    have hf := (boundedSpinNumerator_spec E μ A p d u n s).1
    refine ⟨s,Eq.trans ((splitSpinPoleParts_eq_iff n f a hf ha).2 ⟨g,hg,?_⟩) pole⟩
    have fm : f =ᶠ[𝓝 (0:ℂ)] fun z => a z+z^n*g z := by
      apply boundedSpinNumerator_germ E μ A p d u n nonzero s _ (ha.add ((analyticAt_id.pow n).mul hg))
      filter_upwards [rep,self_mem_nhdsWithin] with z eq ne
      change s.val (d.symm z) = ((a z+z^n*g z)/z^n) • u (d.symm z)
      rw [add_div,mul_div_cancel_left₀ _ (pow_ne_zero n ne)]
      exact eq
    filter_upwards [fm] with z eq
    change f z - a z = z^n*g z
    rw [eq,add_sub_cancel_left]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.splitSpinPoleParts_eq_iff
#print axioms TwoAxisHelicoid.Paper.spinPrincipalRange_iff_prescribed_germ
