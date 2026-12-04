import TwoAxisHelicoid.PaperPolarizedSpinSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

/-- The actual vector space of spin sections holomorphic outside the marked point and
with pole order at most n in the specified spin frame. Values at the puncture are set
to zero so that two functions differing only there represent one section. -/
def boundedPoleSpinSections : Submodule ℂ (∀ y,E y) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  let regular (s : ∀ y,E y) := ∀ y, y ≠ p →
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩ : TotalSpace ℂ E)) y
  let numerator (s : ∀ y,E y) (f : ℂ → ℂ) := AnalyticAt ℂ f 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), s (d.symm z) = (f z / z^n) • u (d.symm z)
  exact {
    carrier := {s | s p = 0 ∧ regular s ∧ ∃ f, numerator s f}
    zero_mem' := by
      refine ⟨rfl, fun _ _ => (contMDiff_zeroSection _ _).contMDiffAt, fun _=>0, analyticAt_const, ?_⟩
      exact Eventually.of_forall (fun z => by simp)
    add_mem' := by
      rintro s t ⟨hs,hr,f,hf,ef⟩ ⟨ht,htR,g,hg,eg⟩
      refine ⟨by simp [hs,ht],(fun y hy => (hr y hy).add_section (htR y hy)),fun z=>f z+g z,hf.add hg,?_⟩
      filter_upwards [ef,eg] with z es et
      simp only [Pi.add_apply,es,et,add_div,add_smul]
    smul_mem' := by
      rintro c s ⟨hs,hr,f,hf,ef⟩
      refine ⟨by simp [hs],(fun y hy => (hr y hy).const_smul_section),fun z=>c*f z,analyticAt_const.mul hf,?_⟩
      filter_upwards [ef] with z es
      simp only [Pi.smul_apply,es,smul_smul,mul_div_assoc] }

theorem boundedPoleSpinSections_mem (s : ∀ y,E y) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    s ∈ boundedPoleSpinSections E μ A p d u n ↔
      s p = 0 ∧ (∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩ : TotalSpace ℂ E)) y) ∧
      ∃ f : ℂ → ℂ,AnalyticAt ℂ f 0 ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ),s (d.symm z) = (f z / z^n) • u (d.symm z) := Iff.rfl

def boundedSpinNumerator (s : boundedPoleSpinSections E μ A p d u n) : ℂ → ℂ := by
  exact ((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).2.2.choose

theorem boundedSpinNumerator_spec (s : boundedPoleSpinSections E μ A p d u n) :
    AnalyticAt ℂ (boundedSpinNumerator E μ A p d u n s) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),s.val (d.symm z) =
        (boundedSpinNumerator E μ A p d u n s z / z^n) • u (d.symm z) :=
  ((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).2.2.choose_spec

/-- All pairwise products of sections bounded in one normalized spin frame
are genuine global one-forms on the punctured surface. -/
theorem boundedSpinNumerator_product_global [T2Space Y] [CompactSpace Y]
    (base : ∀ v,(μ v).1=v.1)
    (sq : ∀ y (c : ℂ) (v : E y),nativeSpinSquareFiber E μ y (c • v) = c^2 • nativeSpinSquareFiber E μ y v)
    (normalized : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1)
    (s t : boundedPoleSpinSections E μ A p d u n) :
    let f := boundedSpinNumerator E μ A p d u n
    IsGlobalPuncturedFormGerm p d (fun z => (f s z / z^n) * (f t z / z^n)) := by
  let := A.fb
  let := A.vb
  let := A.ha
  intro f
  obtain ⟨a,ha,law,germ⟩ := nativePunctureFormCoefficient_isGlobal p d (nativeSpinProduct E μ s t)
    (nativeSpinProduct_holomorphic_off E μ A base p s t
      (((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).2.1)
      (((boundedPoleSpinSections_mem E μ A p d u n t).mp t.property).2.1))
  refine ⟨a,ha,law,EventuallyEq.trans ?_ germ⟩
  filter_upwards [(boundedSpinNumerator_spec E μ A p d u n s).2,
    (boundedSpinNumerator_spec E μ A p d u n t).2,normalized] with z es et unit
  unfold nativePunctureFormCoefficient
  have value := congrArg (fun L : ℂ →L[ℂ] ℂ => L (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)))
    (nativeSpinProduct_in_frame E μ s t u (d.symm z) _ _ (sq _) es et)
  change _ = (f s z/z^n * (f t z/z^n)) * nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) at value
  rw [unit,mul_one] at value
  exact value.symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.boundedPoleSpinSections_mem
#print axioms TwoAxisHelicoid.Paper.boundedSpinNumerator_spec
#print axioms TwoAxisHelicoid.Paper.boundedSpinNumerator_product_global
