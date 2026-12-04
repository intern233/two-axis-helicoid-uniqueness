import TwoAxisHelicoid.PaperCompactSpinFiberData

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Module Filter Function Topology
open scoped Topology

variable {P I : Type*} [TopologicalSpace P]

/-- Local uniform chart data of a family of marked compact spin curves. The
changes of chart and fiber factors below are the ones computed from the
original bundles, not free parameters. The core estimates concern only
these coordinate maps, never the spaces of sections. -/
structure OriginalCompactSpinFamilyCharts (S : P→OriginalCompactSpinFiber I) where
  mark : I
  mark_eq : ∀ t,(S t).mark=mark
  domain : I→Set ℂ
  open_domain : ∀ i,IsOpen (domain i)
  domain_eq : ∀ n t i,((S t).system n).domain i=domain i
  origin : (0:ℂ)∈domain mark
  persistent : ∀ n t i j z,z∈((S t).system n).overlap () i j →
    ∀ᶠ q in 𝓝 t,z∈((S q).system n).overlap () i j
  change_continuous : ∀ n t i j z,z∈((S t).system n).overlap () i j →
    ContinuousAt (fun q=>((S q).system n).change () i j z) t
  factor_continuous : ∀ n t i j z,z∈((S t).system n).overlap () i j →
    ContinuousAt (fun q=>((S q).system n).factor () i j z) t
  core : I→Set ℂ
  compact : ∀ i,IsCompact (core i)
  inside : ∀ i,core i⊆domain i
  bound : ℕ→ℝ
  positive : ∀ n,0<bound n
  cover : ∀ n t,((S t).system n).CoreCover core (bound n) ()

variable {S : P→OriginalCompactSpinFiber I} (B : OriginalCompactSpinFamilyCharts S)

def OriginalCompactSpinFamilyCharts.system (n : ℕ) : SpinVaryingChartSystem P I where
  domain := B.domain
  open_domain := B.open_domain
  overlap t := ((S t).system n).overlap ()
  change t := ((S t).system n).change ()
  factor t := ((S t).system n).factor ()
  in_source t i j z h := (B.domain_eq n t i) ▸ ((S t).system n).in_source () i j z h
  in_target t i j z h := (B.domain_eq n t j) ▸ ((S t).system n).in_target () i j z h
  persistent := B.persistent n
  change_continuous := B.change_continuous n
  factor_continuous := B.factor_continuous n

theorem OriginalCompactSpinFamilyCharts.coefficients_iff (n : ℕ) (t : P) (f : I→ℂ→ℂ) :
    (B.system n).Coefficients t f ↔ ((S t).system n).Coefficients () f := by
  constructor <;> intro h <;> refine ⟨?_,h.2⟩ <;> intro i
  · rw [B.domain_eq n t i]
    exact h.1 i
  · change AnalyticOnNhd ℂ (f i) (B.domain i)
    exact B.domain_eq n t i ▸ h.1 i

theorem OriginalCompactSpinFamilyCharts.separation_iff (n : ℕ) (t : P) :
    (B.system n).JetSeparates B.mark (n+n) t ↔ ((S t).system n).JetSeparates (S t).mark (n+n) () := by
  constructor
  · intro h f sec jet i z hz
    apply h f ((B.coefficients_iff n t f).mpr sec)
    · simpa only [B.mark_eq t] using jet
    · change z∈B.domain i
      exact B.domain_eq n t i ▸ hz
  · intro h f sec jet i z hz
    apply h f ((B.coefficients_iff n t f).mp sec)
    · simpa only [B.mark_eq t] using jet
    · rw [B.domain_eq n t i]
      exact hz

theorem OriginalCompactSpinFamilyCharts.plane_eq (n : ℕ) (t : P) :
    (B.system n).LaurentPlane t B.mark B.origin n=
      ((S t).system n).LaurentPlane () (S t).mark ((S t).origin n) n := by
  ext z
  rw [spinVaryingCharts_laurent_plane_mem (B.system n) t B.mark B.origin n z,spinVaryingCharts_laurent_plane_mem ((S t).system n) () (S t).mark ((S t).origin n) n z]
  simp only [B.mark_eq t,B.coefficients_iff n t]

include B

/-- Analytic parity of the actual original smooth spin line, in every genus,
is locally constant in a family with continuously varying holomorphic
coordinates and locally controlled trivializations. -/
theorem originalSpinFamily_analyticParity_locallyConstant [Finite I] :
    IsLocallyConstant (fun t=> (S t).dimension%2) := by
  apply spinCompactChartFamily_local_parity B.system B.mark (fun _=>B.origin) (fun _=>B.core)
    (fun _=>B.compact) (fun _=>B.inside) B.bound B.positive _ (fun t=>(S t).dimension) _ _
  · intro n t i z hz
    apply B.cover n t i z
    rw [B.domain_eq n t i]
    exact hz
  · intro t
    obtain ⟨N,sep⟩ := (S t).eventual_separation
    exact ⟨N+1,by omega,(B.separation_iff _ _).mpr (sep _ (by omega))⟩
  · intro n pos t sep
    have original := (S t).fiber_dimension n pos ((B.separation_iff n t).mp sep)
    dsimp only
    rw [B.plane_eq n t]
    exact original

theorem originalSpinFamily_analyticParity_connected [Finite I] [PreconnectedSpace P] (p q : P) :
    (-1:ℝ)^(S p).dimension=(-1:ℝ)^(S q).dimension := by
  have constant := IsLocallyConstant.iff_is_const.mp (originalSpinFamily_analyticParity_locallyConstant B) p q
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (S q).dimension,constant]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinFamily_analyticParity_locallyConstant
#print axioms TwoAxisHelicoid.Paper.originalSpinFamily_analyticParity_connected

