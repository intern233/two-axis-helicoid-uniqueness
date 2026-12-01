import TwoAxisHelicoid.PaperTorusSpinRootClassification
import TwoAxisHelicoid.PaperQuadraticRootEquivalence

/-! Classification of arbitrary actual complex quadratic spin lines on the
compact quotient torus, as complex-linear topological bundles preserving the
actual cotangent square map. No cover-classification conclusion is input. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def multiplierQuadraticCoefficient (v : (analyticMultiplierBundleCore L χ).TotalSpace) : ℂ :=
  (show ℂ from v.2)^2

theorem multiplierQuadraticCoefficient_continuous : Continuous (multiplierQuadraticCoefficient L χ) :=
  (multiplier_bundle_square_analytic L χ).continuous

theorem multiplierQuadraticCoefficient_homogeneous (b : PeriodTorus L) (a : ℂ)
    (v : (analyticMultiplierBundleCore L χ).Fiber b) :
    multiplierQuadraticCoefficient L χ ⟨b,a • v⟩=a^2*multiplierQuadraticCoefficient L χ ⟨b,v⟩ := by
  change (a*(show ℂ from v))^2=a^2*(show ℂ from v)^2
  ring

theorem multiplierQuadraticCoefficient_surjective (b : PeriodTorus L) :
    Function.Surjective (fun v : (analyticMultiplierBundleCore L χ).Fiber b =>
      multiplierQuadraticCoefficient L χ ⟨b,v⟩) := by
  intro c
  exact ⟨Complex.sqrt c,complex_sqrt_square c⟩

theorem multiplierQuadraticRootDeck (r : MultiplierSquareRootCover L χ) :
    quadraticLineRootDeck (analyticMultiplierBundleCore L χ).Fiber
      (multiplierQuadraticCoefficient L χ) (multiplierQuadraticCoefficient_homogeneous L χ) r=
        multiplierSquareRootDeck L χ r := by
  apply Subtype.ext
  exact (multiplierSquareRootDeck_neg L χ r).symm

/-- Equality of the actual torus covectors is determined by the base
and value at the actual flat unit tangent vector. -/
theorem torusCotangentTotal_ext_unit (v w : TorusCotangentTotal L) (hb : v.1=w.1)
    (hu : (show ℂ →L[ℂ] ℂ from v.2) 1=(show ℂ →L[ℂ] ℂ from w.2) 1) : v=w := by
  apply (Bundle.TotalSpace.toProd (PeriodTorus L) (ℂ →L[ℂ] ℂ)).injective
  apply Prod.ext hb
  apply ContinuousLinearMap.ext
  intro z
  let A : ℂ →L[ℂ] ℂ := v.2
  let B : ℂ →L[ℂ] ℂ := w.2
  change A z=B z
  calc
    A z=A (z • (1 : ℂ)) := by rw [smul_eq_mul,mul_one]
    _=z • A 1 := map_smul A _ _
    _=z • B 1 := congrArg (fun a : ℂ => z • a) hu
    _=B (z • (1 : ℂ)) := (map_smul B z 1).symm
    _=B z := by rw [smul_eq_mul,mul_one]

variable (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- All arbitrary actual torus spin lines admit a model, with an actual
fiberwise complex-linear total-space homeomorphism preserving μ. The result
is topological; smooth/holomorphic upgrades are separate assertions. -/
theorem torus_spin_line_model_exists
    (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L) (hμ : Continuous μ)
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
          ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,μ (G v)=multiplierSpinCotangentMap L χ v) := by
  let P := torusSpinSquareCoefficient L E μ
  have hP : Continuous P := torusSpinSquareCoefficient_continuous L E μ hμ
  have hPhom := torusSpinSquareCoefficient_homogeneous L E μ hhom
  have hPsurj := torusSpinSquareCoefficient_fiber_surjective L E μ hbase hsurj
  obtain ⟨χ,H,hb,hd⟩ := torus_quadratic_line_root_classification L E P hP hPhom hPsurj
  let M := (analyticMultiplierBundleCore L χ).Fiber
  let Q := multiplierQuadraticCoefficient L χ
  let H₀ := multiplierSquareRootHomeomorph L χ
  let K : QuadraticLineRoots M Q ≃ₜ QuadraticLineRoots E P := H₀.symm.trans H
  have hKbase : ∀ r : QuadraticLineRoots M Q,(K r).1.1=r.1.1 := by
    intro r
    change (H (H₀.symm r)).1.1=r.1.1
    have h₁ := hb (H₀.symm r)
    have h₂ := latticeSignToSquareRoot_projection L χ (H₀.symm r)
    change (H₀ (H₀.symm r)).1.1=latticeSignCoverProjection L χ (H₀.symm r) at h₂
    have h₃ := congrArg (fun u : MultiplierSquareRootCover L χ => u.1.1) (H₀.apply_symm_apply r)
    exact h₁.trans (h₂.symm.trans h₃)
  have hKdeck : ∀ r : QuadraticLineRoots M Q,
      K (quadraticLineRootDeck M Q (multiplierQuadraticCoefficient_homogeneous L χ) r)=
        quadraticLineRootDeck E P hPhom (K r) := by
    intro r
    calc
      K (quadraticLineRootDeck M Q (multiplierQuadraticCoefficient_homogeneous L χ) r)=
          K (multiplierSquareRootDeck L χ r) := congrArg K (multiplierQuadraticRootDeck L χ r)
      _=H (latticeSignCoverDeck L χ (H₀.symm r)) := congrArg H (H₀.symm_apply_apply (latticeSignCoverDeck L χ (H₀.symm r)))
      _=quadraticLineRootDeck E P hPhom (K r) := hd (H₀.symm r)
  obtain ⟨G,hGlin,hGsq,_⟩ := quadratic_root_homeomorph_extends_linearly M E Q P
    (multiplierQuadraticCoefficient_homogeneous L χ) hPhom
    (multiplierQuadraticCoefficient_surjective L χ) K hKbase hKdeck
    (multiplierQuadraticCoefficient_continuous L χ) hP hPsurj
  refine ⟨χ,G,hGlin,?_⟩
  intro v
  apply torusCotangentTotal_ext_unit L
  · obtain ⟨g,hg⟩ := hGlin v.1
    rw [hbase]
    have hv := congrArg Bundle.TotalSpace.proj (hg v.2)
    exact hv
  · change torusSpinSquareCoefficient L E μ (G v)=(show ℂ from v.2)^2*1
    rw [mul_one]
    exact hGsq v

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_spin_line_model_exists
