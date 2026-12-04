import TwoAxisHelicoid.PaperFiniteBoundedSpinPoleSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

theorem splitLaurentJet_eq_zero_iff (n : ℕ) (a : ℕ → ℂ) :
    splitLaurentJet n a = 0 ↔ ∀ i < n+n,a i = 0 := by
  constructor
  · intro h i hi
    by_cases lt : i<n
    · exact (splitLaurentJet_pole_zero_iff n a).1 (congrArg Prod.snd h) i lt
    · let j : Fin n := ⟨i-n,by omega⟩
      have val := congrFun (congrArg Prod.fst h) j
      change a (n+(i-n)) = 0 at val
      rwa [show n+(i-n)=i by omega] at val
  · intro h
    apply Prod.ext
    · funext i
      exact h (n+i.val) (by have := i.isLt; omega)
    · exact (splitLaurentJet_pole_zero_iff n a).2 (fun i hi => h i (by omega))

theorem full_spin_jet_zero_iff_divisible (n : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    splitLaurentJet n (spinTaylorCoefficient f) = 0 ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 (0:ℂ)] fun z=>z^(n+n)*g z := by
  rw [← analytic_spin_pole_zero_iff (n+n) f hf,splitLaurentJet_eq_zero_iff,splitLaurentJet_pole_zero_iff]

private theorem extend_scalar_germ {w : ℂ} {a b : ℂ → ℂ}
    (ha : ContinuousAt a w) (hb : ContinuousAt b w) (eq : a =ᶠ[𝓝[≠] w] b) :
    a =ᶠ[𝓝 w] b := by
  have point := tendsto_nhds_unique_of_eventuallyEq ha.continuousWithinAt hb.continuousWithinAt eq
  filter_upwards [eventually_nhdsWithin_iff.mp eq] with z hz
  by_cases zw : z=w
  · simpa only [zw] using point
  · exact hz zw

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y)

/-- A section divisible by the nth power of an arbitrary centered holomorphic
coordinate has zero jets of all orders below n in the preferred bundle and base charts. -/
theorem spinSection_preferred_jets_of_centered_power
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (hu : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p)
    (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) (n : ℕ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (rep : ∀ᶠ z in 𝓝[≠] (0:ℂ), S (d.symm z) = (z^n*g z) • u (d.symm z)) :
    ∀ i < n,holomorphicLineSectionJet E p i S = 0 := by
  let c := chartAt ℂ p
  let w := c p
  let e := trivializationAt ℂ E p
  let f := bundleSectionLocalCoefficient E S p p
  let v (z : ℂ) := (e ⟨c.symm z,u (c.symm z)⟩).2
  let t (z : ℂ) := d (c.symm z)
  have cp : p ∈ c.source := mem_chart_source ℂ p
  have ct : w ∈ c.target := c.map_source cp
  have center : c.symm w=p := c.left_inv cp
  have tz : t w=0 := by simp [t,center,h0]
  have ep : p ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E p
  have inv := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) ct
  have hdc := contMDiffAt_of_mem_maximalAtlas hd hp
  have hc := (e.contMDiffAt_section_iff ep).mp hu
  rw [← center] at hdc hc
  have ht : AnalyticAt ℂ t w := (hdc.comp w inv).contDiffAt.analyticAt
  have hv : AnalyticAt ℂ v w := (hc.comp w inv).contDiffAt.analyticAt
  have hf : AnalyticAt ℂ f w := holomorphicSectionCoefficient_self E S p
  have ord : (1:ℕ) ≤ analyticOrderAt t w := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ht).2
    intro i ilt
    have eq : i=0 := by omega
    simpa only [eq,iteratedDeriv_zero] using tz
  obtain ⟨q,hq,powRep⟩ := (natCast_le_analyticOrderAt ht).1 ord
  let b (z : ℂ) := q z ^ n * g (t z) * v z
  have hcomp : AnalyticAt ℂ (g ∘ t) w := (tz ▸ hg).comp ht
  have hb : AnalyticAt ℂ b w := ((hq.pow n).mul hcomp).mul hv
  have coord : f =ᶠ[𝓝[≠] w] fun z=>(z-w)^n*b z := by
    have ed : ∀ᶠ z in 𝓝 w,c.symm z ∈ e.baseSet ∧ c.symm z ∈ d.source := by
      apply (c.symm.continuousAt ct).eventually (p:=fun y=>y ∈ e.baseSet ∧ y ∈ d.source)
      rw [center]
      exact inter_mem (e.open_baseSet.mem_nhds ep) (d.open_source.mem_nhds hp)
    have tgt : ∀ᶠ z in 𝓝 w,z ∈ c.target := c.open_target.mem_nhds ct
    have r : ∀ᶠ z in 𝓝 w,t z ≠ 0 → S (d.symm (t z)) = ((t z)^n*g (t z)) • u (d.symm (t z)) := by
      apply ht.continuousAt.tendsto.eventually (p:=fun z=> z ≠ 0 → S (d.symm z) = (z^n*g z) • u (d.symm z))
      rw [tz]
      exact eventually_nhdsWithin_iff.mp rep
    filter_upwards [ed.filter_mono nhdsWithin_le_nhds,tgt.filter_mono nhdsWithin_le_nhds,
      r.filter_mono nhdsWithin_le_nhds,powRep.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz zt hr hqz zw
    have nz : t z ≠ 0 := by
      intro eq
      have cpz := d.injOn hz.2 hp (eq.trans h0.symm)
      exact zw ((c.right_inv zt).symm.trans (congrArg c cpz))
    have sr := hr nz
    change S (d.symm (d (c.symm z))) = ((t z)^n*g (t z)) • u (d.symm (d (c.symm z))) at sr
    rw [d.left_inv hz.2] at sr
    have linear := congrArg (e.linearEquivAt ℂ _ hz.1) sr
    rw [map_smul] at linear
    change f z = ((t z)^n*g (t z))*v z at linear
    change t z=(z-w)^1*q z at hqz
    change f z = (z-w)^n*(q z^n*g (t z)*v z)
    rw [linear,hqz,pow_one,mul_pow]
    ring
  have hb' : AnalyticAt ℂ (fun z=>(z-w)^n*b z) w := (((analyticAt_id.sub analyticAt_const).pow n).mul hb)
  have eqfull := extend_scalar_germ hf.continuousAt hb'.continuousAt coord
  have order : (n : ℕ∞) ≤ analyticOrderAt f w := (natCast_le_analyticOrderAt hf).2 ⟨b,hb,eqfull⟩
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1 order

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.splitLaurentJet_eq_zero_iff
#print axioms TwoAxisHelicoid.Paper.full_spin_jet_zero_iff_divisible
#print axioms TwoAxisHelicoid.Paper.spinSection_preferred_jets_of_centered_power
