import TwoAxisHelicoid.PaperActualSpinPoleJetSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

omit [IsManifold 𝓘(ℂ) ω Y] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)] in
theorem normalizedSpinFrame_nonzero
    (sq : ∀ y (c : ℂ) (v : E y),nativeSpinSquareFiber E μ y (c • v) = c^2 • nativeSpinSquareFiber E μ y v)
    (norm : ∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1) :
    ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0 := by
  filter_upwards [norm] with z h
  intro e
  have ev := congrArg (fun L : ℂ →L[ℂ] ℂ => L (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)))
    (sq (d.symm z) 0 (0 : E (d.symm z)))
  change nativeSpinSquareFiber E μ (d.symm z) ((0:ℂ) • 0) _ = (0:ℂ)^2 * _ at ev
  simp [e,show nativeSpinSquareFiber E μ (d.symm z) 0 (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 0 by simpa using ev] at h

theorem boundedSpinNumerator_germ (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (s : boundedPoleSpinSections E μ A p d u n) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (rep : ∀ᶠ z in 𝓝[≠] (0:ℂ),s.val (d.symm z) = (f z / z^n) • u (d.symm z)) :
    boundedSpinNumerator E μ A p d u n s =ᶠ[𝓝 (0:ℂ)] f := by
  let g := boundedSpinNumerator E μ A p d u n s
  obtain ⟨hg,eg⟩ := boundedSpinNumerator_spec E μ A p d u n s
  have deleted : g =ᶠ[𝓝[≠] (0:ℂ)] f := by
    filter_upwards [eg,rep,nonzero.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hs hf hn hz
    have eq := smul_left_injective ℂ hn (hs.symm.trans hf)
    exact (div_left_inj' (pow_ne_zero n hz)).mp eq
  have center : g 0 = f 0 := tendsto_nhds_unique
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (g 0))))
    ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' deleted.symm)
  have all := eventually_nhdsWithin_iff.mp deleted
  filter_upwards [all] with z hz
  by_cases eq : z = 0
  · simpa only [eq] using center
  · exact hz eq

/-- Pole-cleared Taylor coefficients are linear in the actual global section.
The definition is independent of the analytic extensions chosen in its construction. -/
def boundedSpinTaylorLinear (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) :
    boundedPoleSpinSections E μ A p d u n →ₗ[ℂ] (ℕ → ℂ) where
  toFun := fun s => spinTaylorCoefficient (boundedSpinNumerator E μ A p d u n s)
  map_add' := by
    intro s t
    let f := boundedSpinNumerator E μ A p d u n
    obtain ⟨hs,es⟩ := boundedSpinNumerator_spec E μ A p d u n s
    obtain ⟨ht,et⟩ := boundedSpinNumerator_spec E μ A p d u n t
    have ge : f (s+t) =ᶠ[𝓝 (0:ℂ)] f s + f t := by
      apply boundedSpinNumerator_germ E μ A p d u n nonzero (s+t) _ (hs.add ht)
      filter_upwards [es,et] with z ez tz
      change s.val (d.symm z) + t.val (d.symm z) = ((f s z + f t z)/z^n) • u (d.symm z)
      rw [ez,tz,add_div,add_smul]
    funext i
    change iteratedDeriv i (f (s+t)) 0 / _ = iteratedDeriv i (f s) 0 / _ + iteratedDeriv i (f t) 0 / _
    rw [ge.iteratedDeriv_eq i,iteratedDeriv_add hs.contDiffAt ht.contDiffAt,add_div]
  map_smul' := by
    intro c s
    let f := boundedSpinNumerator E μ A p d u n
    obtain ⟨hs,es⟩ := boundedSpinNumerator_spec E μ A p d u n s
    have ge : f (c • s) =ᶠ[𝓝 (0:ℂ)] fun z => c * f s z := by
      apply boundedSpinNumerator_germ E μ A p d u n nonzero (c • s) _ (analyticAt_const.mul hs)
      filter_upwards [es] with z ez
      change c • s.val (d.symm z) = ((c * f s z)/z^n) • u (d.symm z)
      rw [ez,smul_smul,mul_div_assoc]
    funext i
    change iteratedDeriv i (f (c • s)) 0 / _ = c * (iteratedDeriv i (f s) 0 / _)
    rw [ge.iteratedDeriv_eq i,iteratedDeriv_const_mul_field,mul_div_assoc]

def splitLaurentJetLinear (n : ℕ) : (ℕ → ℂ) →ₗ[ℂ] SpinJetSide n × Module.Dual ℂ (SpinJetSide n) where
  toFun := splitLaurentJet n
  map_add' := by
    intro a b
    apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro x
      change (∑ i : Fin n,(a (n-1-i.val)+b (n-1-i.val))*x i) = _ + _
      simp [add_mul,Finset.sum_add_distrib,splitLaurentJet]
  map_smul' := by
    intro c a
    apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro x
      change (∑ i : Fin n,(c*a (n-1-i.val))*x i) = c*_
      simp [splitLaurentJet,mul_assoc,Finset.mul_sum]

/-- The actual split Laurent evaluation of global sections, with the pole part
and regular part both retained. -/
def boundedSpinPoleJetLinear (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) :
    boundedPoleSpinSections E μ A p d u n →ₗ[ℂ] SpinJetSide n × Module.Dual ℂ (SpinJetSide n) :=
  (splitLaurentJetLinear n).comp (boundedSpinTaylorLinear E μ A p d u n nonzero)

theorem boundedSpinPoleJetLinear_range (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) :
    LinearMap.range (boundedSpinPoleJetLinear E μ A p d u n nonzero) =
      Submodule.span ℂ (Set.range (fun s => splitLaurentJet n
        (spinTaylorCoefficient (boundedSpinNumerator E μ A p d u n s)))) := by
  exact (Submodule.span_eq (LinearMap.range (boundedSpinPoleJetLinear E μ A p d u n nonzero))).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalizedSpinFrame_nonzero
#print axioms TwoAxisHelicoid.Paper.boundedSpinNumerator_germ
#print axioms TwoAxisHelicoid.Paper.boundedSpinTaylorLinear
#print axioms TwoAxisHelicoid.Paper.boundedSpinPoleJetLinear_range
