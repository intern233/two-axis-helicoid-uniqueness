import TwoAxisHelicoid.PaperSpinChartNormalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter
open scoped Topology

variable {P I : Type*} [TopologicalSpace P] [Finite I] (G : SpinVaryingChartSystem P I)

def SpinVaryingChartSystem.JetIncidence (mark : I) (N : ℕ) : Set (P×(Fin N→ℂ)) :=
  {x | ∃ f,G.Coefficients x.1 f ∧ ∀ m : Fin N,spinTaylorCoefficient (f mark) m.val=x.2 m}

def SpinVaryingChartSystem.JetSeparates (mark : I) (N : ℕ) (p : P) : Prop :=
  ∀ f,G.Coefficients p f → (∀ m : Fin N,spinTaylorCoefficient (f mark) m.val=0) →
    ∀ i,∀ z∈G.domain i,f i z=0

/-- An ultralimit of jets from actual holomorphic coefficient sections
is still an actual section jet. Separating jets are needed only on the
limiting fiber. Compact-core control suffices for all other fibers. -/
theorem spinVaryingCharts_actual_limit_jet (K : I → Set ℂ)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆G.domain i)
    (mark : I) (origin : (0:ℂ)∈G.domain mark) {C : ℝ} (positive : 0<C)
    (N : ℕ) {p : P} (inj : G.JetSeparates mark N p)
    {A : Type*} (l : Ultrafilter A) (t : A → P) (v : A → (Fin N→ℂ)) (target : Fin N→ℂ)
    (tlim : Tendsto t (l:Filter A) (𝓝 p))
    (vlim : Tendsto v (l:Filter A) (𝓝 target))
    (covers : ∀ᶠ k in (l:Filter A),G.CoreCover K C (t k))
    (rep : ∀ᶠ k in (l:Filter A),(t k,v k)∈G.JetIncidence mark N) :
    (p,target)∈G.JetIncidence mark N := by
  classical
  let good := fun k=>G.CoreCover K C (t k) ∧ (t k,v k)∈G.JetIncidence mark N
  have eventual : ∀ᶠ k in (l:Filter A),good k := covers.and rep
  have data (k : A) : ∃ (a : ℝ) (f : I→ℂ→ℂ),good k →
      0<a ∧ a≤1 ∧ G.Coefficients (t k) f ∧
      (∀ i,MapsTo (f i) (G.domain i) (closedBall 0 1)) ∧
      (a≤1/2 → ∃ i,∃ z∈K i,1/(2*C)≤‖f i z‖) ∧
      (∀ m : Fin N,spinTaylorCoefficient (f mark) m.val=(a:ℂ)*v k m) := by
    by_cases h : good k
    · obtain ⟨s,hs,jet⟩ := h.2
      obtain ⟨a,ha,hb,bound,core⟩ := spinVaryingCharts_normalization G K compact inside positive h.1 s hs
      refine ⟨a,(fun i z=>(a:ℂ)*s i z),fun _=>⟨ha,hb,G.scale hs a,bound,core,?_⟩⟩
      intro m
      rw [spinTaylorCoefficient_const_mul,jet m]
    · exact ⟨1,fun _ _=>0,fun contra=>(h contra).elim⟩
  choose a f ha using data
  have spec := eventual.mono fun k hk=>ha k hk
  have unit : ∀ᶠ k in (l:Filter A),a k∈Set.Icc (0:ℝ) 1 := spec.mono fun k hk=>⟨hk.1.le,hk.2.1⟩
  obtain ⟨c,hc,clim⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map a) unit
  have scalarLimit : Tendsto a (l:Filter A) (𝓝 c) := clim
  have clim' : Tendsto (fun k=>(a k:ℂ)) (l:Filter A) (𝓝 (c:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp clim
  obtain ⟨g,hg,converge,jetlim⟩ := spinVaryingCharts_montel G l t p tlim f
    (spec.mono fun k hk=>hk.2.2.1) (fun i=>spec.mono fun k hk=>hk.2.2.2.1 i)
  have jet (m : Fin N) : spinTaylorCoefficient (g mark) m.val=(c:ℂ)*target m :=
    tendsto_nhds_unique_of_eventuallyEq (jetlim mark origin m.val)
      (clim'.mul ((continuous_apply m).continuousAt.tendsto.comp vlim)) (spec.mono fun k hk=>hk.2.2.2.2.2 m)
  have notzero : c≠0 := by
    intro zero
    have small : ∀ᶠ k in (l:Filter A),a k≤1/2 := by
      apply (scalarLimit.eventually (gt_mem_nhds (show c<(1/2:ℝ) by rw [zero]; norm_num))).mono
      exact fun _ z=>z.le
    have low := spec.and small |>.mono fun k hk=>hk.1.2.2.2.2.1 hk.2
    obtain ⟨i,z,hz,bound⟩ := spinVaryingCharts_nonzero_core_limit G l K compact inside f g hg.1 converge low
    have flat := inj g hg (fun m=>by simpa only [zero,Complex.ofReal_zero,zero_mul] using jet m) i z (inside i hz)
    rw [flat,norm_zero] at bound
    exact (not_le_of_gt (by positivity : 0<1/(2*C))) bound
  have nc : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr notzero
  refine ⟨fun i z=>(c:ℂ)⁻¹*g i z,G.scale hg (c:ℂ)⁻¹,?_⟩
  intro m
  rw [spinTaylorCoefficient_const_mul,jet m,inv_mul_cancel_left₀ nc]

/-- Closed incidence of the jets of a changing holomorphic line (including
the one-point pole twist), proved from the compact chart cover and ordinary
holomorphic transition identities. -/
theorem spinVaryingCharts_closed_jet_incidence (K : I → Set ℂ)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆G.domain i)
    (mark : I) (origin : (0:ℂ)∈G.domain mark) {C : ℝ} (positive : 0<C)
    (covers : ∀ t,G.CoreCover K C t) (N : ℕ) (inj : ∀ p,G.JetSeparates mark N p) :
    IsClosed (G.JetIncidence mark N) := by
  apply isClosed_iff_ultrafilter.mpr
  rintro ⟨p,v⟩ l lim mem
  exact spinVaryingCharts_actual_limit_jet G K compact inside mark origin positive N (inj p) l
    Prod.fst Prod.snd v (continuous_fst.continuousAt.tendsto.mono_left lim)
    (continuous_snd.continuousAt.tendsto.mono_left lim) (Eventually.of_forall fun k=>covers k.1) mem

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_actual_limit_jet
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_closed_jet_incidence

