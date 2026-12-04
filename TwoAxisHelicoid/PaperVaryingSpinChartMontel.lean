import TwoAxisHelicoid.PaperSpinJetPlaneIncidence
import TwoAxisHelicoid.HolomorphicDiskNormalFamily
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter
open scoped Topology

/-- Chart overlap data for a varying line bundle. The coordinate and the
fiber multiplier on an overlap are allowed to vary with the parameter. -/
structure SpinVaryingChartSystem (P I : Type*) [TopologicalSpace P] where
  domain : I → Set ℂ
  open_domain : ∀ i,IsOpen (domain i)
  overlap : P → I → I → Set ℂ
  change : P → I → I → ℂ → ℂ
  factor : P → I → I → ℂ → ℂ
  in_source : ∀ p i j z,z∈overlap p i j → z∈domain i
  in_target : ∀ p i j z,z∈overlap p i j → change p i j z∈domain j
  persistent : ∀ p i j z,z∈overlap p i j → ∀ᶠ t in 𝓝 p,z∈overlap t i j
  change_continuous : ∀ p i j z,z∈overlap p i j → ContinuousAt (fun t=>change t i j z) p
  factor_continuous : ∀ p i j z,z∈overlap p i j → ContinuousAt (fun t=>factor t i j z) p

variable {P I : Type*} [TopologicalSpace P]
variable (G : SpinVaryingChartSystem P I)

/-- Holomorphic local coefficients obeying the actual overlap equations. -/
def SpinVaryingChartSystem.Coefficients (t : P) (f : I → ℂ → ℂ) : Prop :=
  (∀ i,AnalyticOnNhd ℂ (f i) (G.domain i)) ∧
  ∀ i j z,z∈G.overlap t i j → f i z=G.factor t i j z*f j (G.change t i j z)

/-- Uniform convergence on compacta of holomorphic functions implies
convergence of every Taylor coefficient of the marked numerator. -/
theorem analyticSpinTaylorCoefficient_limit {ι : Type*} {l : Filter ι}
    {U : Set ℂ} (op : IsOpen U) (origin : (0:ℂ)∈U) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hol : ∀ᶠ k in l,AnalyticOnNhd ℂ (f k) U) (lim : TendstoLocallyUniformlyOn f g l U) (m : ℕ) :
    Tendsto (fun k=>spinTaylorCoefficient (f k) m) l (𝓝 (spinTaylorCoefficient g m)) := by
  have inductionStep (n : ℕ) :
      (∀ᶠ k in l,AnalyticOnNhd ℂ (iteratedDeriv n (f k)) U) ∧
        TendstoLocallyUniformlyOn (fun k=>iteratedDeriv n (f k)) (iteratedDeriv n g) l U := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using And.intro hol lim
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.mono fun k h z hz=>(h z hz).deriv,
        ih.2.deriv (ih.1.mono fun _ h=>h.differentiableOn) op⟩
  exact ((inductionStep m).2.tendsto_at origin).div_const _

/-- Bounded chart representatives have simultaneous holomorphic limits, with
the overlap identities and every marked Taylor coefficient passing to the
limit even though the original coordinate changes move. -/
theorem spinVaryingCharts_montel {ι : Type*} (l : Ultrafilter ι)
    (t : ι → P) (p : P) (parameter : Tendsto t (l:Filter ι) (𝓝 p))
    (f : ι → I → ℂ → ℂ) (sections : ∀ᶠ k in (l:Filter ι),G.Coefficients (t k) (f k))
    (bounded : ∀ i,∀ᶠ k in (l:Filter ι),MapsTo (f k i) (G.domain i) (closedBall 0 1)) :
    ∃ g : I → ℂ → ℂ,G.Coefficients p g ∧
      (∀ i,TendstoLocallyUniformlyOn (fun k=>f k i) (g i) (l:Filter ι) (G.domain i)) ∧
      (∀ i,(0:ℂ)∈G.domain i → ∀ m,
        Tendsto (fun k=>spinTaylorCoefficient (f k i) m) (l:Filter ι) (𝓝 (spinTaylorCoefficient (g i) m))) := by
  have localLimit (i : I) : ∃ g : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun k=>f k i) g (l:Filter ι) (G.domain i) ∧ AnalyticOnNhd ℂ g (G.domain i) := by
    obtain ⟨g,conv,analytic,_⟩ := TwoAxisHelicoid.bounded_holomorphic_disk_normal_limit l (fun k=>f k i)
      (U:=G.domain i) (by
        intro z hz
        obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp (G.open_domain i) z hz
        refine ⟨r,pos,sub,?_⟩
        filter_upwards [sections,bounded i] with k sec bound
        exact ⟨(sec.1 i).differentiableOn.mono sub,bound.mono sub Subset.rfl⟩)
    exact ⟨g,conv,analytic⟩
  choose g conv hol using localLimit
  refine ⟨g,⟨hol,?_⟩,conv,fun i h m=>analyticSpinTaylorCoefficient_limit (G.open_domain i) h (sections.mono fun k sec=>sec.1 i) (conv i) m⟩
  intro i j z hz
  have tgt := G.in_target p i j z hz
  have moved := (G.change_continuous p i j z hz).tendsto.comp parameter
  have right := (conv j).tendsto_comp (hol j _ tgt).continuousAt.continuousWithinAt tgt
    ((G.open_domain j).nhdsWithin_eq tgt ▸ moved)
  have factor := (G.factor_continuous p i j z hz).tendsto.comp parameter
  exact tendsto_nhds_unique_of_eventuallyEq ((conv i).tendsto_at (G.in_source p i j z hz))
    (factor.mul right) (by
      filter_upwards [sections,parameter.eventually (G.persistent p i j z hz)] with k sec hk
      exact sec.2 i j z hk)

/-- For finitely many patch cores, a normalized nonzero section cannot lose
all its mass in a chart boundary. The conclusion gives an actual nonzero
value of the limiting section on one of the compact cores. -/
theorem spinVaryingCharts_nonzero_core_limit [Finite I] {ι : Type*} (l : Ultrafilter ι)
    (K : I → Set ℂ) (compact : ∀ i,IsCompact (K i)) (inner : ∀ i,K i⊆G.domain i)
    (f : ι → I → ℂ → ℂ) (g : I → ℂ → ℂ)
    (hol : ∀ i,AnalyticOnNhd ℂ (g i) (G.domain i))
    (conv : ∀ i,TendstoLocallyUniformlyOn (fun k=>f k i) (g i) (l:Filter ι) (G.domain i))
    {δ : ℝ} (lower : ∀ᶠ k in (l:Filter ι),∃ i,∃ z∈K i,δ≤‖f k i z‖) :
    ∃ i,∃ z∈K i,δ≤‖g i z‖ := by
  classical
  obtain ⟨i,hi⟩ := l.eventually_exists_iff.mp lower
  let x := fun k=>if h : ∃ z∈K i,δ≤‖f k i z‖ then h.choose else 0
  have points : ∀ᶠ k in (l:Filter ι),x k∈K i ∧ δ≤‖f k i (x k)‖ := by
    filter_upwards [hi] with k hk
    simpa only [x,dite_eq_left hk] using hk.choose_spec
  obtain ⟨z,hz,hlim⟩ := (compact i).ultrafilter_le_nhds' (l.map x) (points.mono fun _ h=>h.1)
  have op := (G.open_domain i).nhdsWithin_eq (inner i hz)
  have step := (conv i).tendsto_comp (hol i _ (inner i hz)).continuousAt.continuousWithinAt (inner i hz) (op ▸ hlim)
  exact ⟨i,z,hz,ge_of_tendsto step.norm (points.mono fun _ h=>h.2)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.analyticSpinTaylorCoefficient_limit
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_montel
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_nonzero_core_limit

