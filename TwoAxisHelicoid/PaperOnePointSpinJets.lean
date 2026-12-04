import TwoAxisHelicoid.PaperActualCompactSpinSectionDimension

/-! Genuine one-point jet separation for compact spin curves. The point is arbitrary,
and for that point one finite order suffices for all holomorphic sections. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Complex Set Bundle
open scoped ContDiff Manifold

private theorem finite_initial_segment_of_separating_forms {H : Type*}
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H] (j : ℕ → H →ₗ[ℂ] ℂ)
    (separate : ∀ x : H, (∀ i, j i x = 0) → x = 0) :
    ∃ n, Function.Injective (LinearMap.pi (fun i : Fin n => j i.val)) := by
  classical
  let jet := fun n => LinearMap.pi (fun i : Fin n => j i.val)
  let K := fun n => LinearMap.ker (jet n)
  have ker_iff (n : ℕ) (x : H) : x ∈ K n ↔ ∀ i < n, j i x = 0 := by
    change (jet n) x = 0 ↔ _
    constructor
    · intro eq i hi
      exact congrFun eq ⟨i,hi⟩
    · intro h
      exact funext (fun i => h i.val i.isLt)
  have decreasing {m n : ℕ} (hm : m ≤ n) : K n ≤ K m := by
    intro x hx
    exact (ker_iff _ _).2 fun i hi => (ker_iff _ _).1 hx i (lt_of_lt_of_le hi hm)
  have eligible : ∃ d : ℕ, ∃ n : ℕ, finrank ℂ (K n) = d := ⟨_,0,rfl⟩
  obtain ⟨m,hm⟩ := Nat.find_spec eligible
  have stable (k : ℕ) (hk : m ≤ k) : K k = K m := by
    apply Submodule.eq_of_le_of_finrank_le (decreasing hk)
    rw [hm]
    exact Nat.find_min' eligible ⟨k,rfl⟩
  refine ⟨m,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.2 ?_)⟩
  intro x hx
  apply separate x
  intro i
  let k := max m (i+1)
  have h : x ∈ K k := (stable k (le_max_left _ _)).symm ▸ hx
  exact (ker_iff k x).1 h i (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))

section Holomorphic
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable [CompactSpace Y] [PreconnectedSpace Y]

/-- Every holomorphic section of a compact connected complex curve is recovered from
finitely many Taylor derivatives at any prescribed point, uniformly in the section. -/
theorem holomorphicLineSection_onePointJets_injective (p : Y) :
    ∃ n, Function.Injective
      (LinearMap.pi (fun i : Fin n => holomorphicLineSectionJet E p i.val)) := by
  let := compactHolomorphicLineSection_finite E
  apply finite_initial_segment_of_separating_forms
  intro S vanish
  by_contra nonzero
  apply holomorphicSectionCoefficient_order_ne_top E S nonzero p
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (holomorphicSectionCoefficient_self E S p)).2
  exact fun i _hi => vanish i
end Holomorphic

section Spin
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable (hμ : IsSurfaceSpinSquare E μ)

/-- A section of the paper's original smooth spin square, lifted to the compatible
holomorphic atlas, with precisely its original point values. -/
def originalH0ToAtlasSections (A : SpinHolomorphicAtlas E μ) :
    let H := surfaceOriginalSpinH0 E μ hμ
    letI := A.fb
    letI := A.vb
    letI := A.ha
    H →ₗ[ℂ] ContMDiffSection 𝓘(ℂ) ℂ ω E := by
  let O := surfaceOriginalSpinH0 E μ hμ
  have eq : O = spinAtlasH0Range E μ A := surfaceOriginalSpinH0_eq_range E μ hμ A
  letI := A.fb
  letI := A.vb
  letI := A.ha
  let f := spinAtlasSectionInclusion E μ A
  have inj : Function.Injective f := fun _ _ h => ContMDiffSection.ext (fun p=>congrFun h p)
  exact (LinearEquiv.ofInjective f inj).symm.toLinearMap.comp (Submodule.inclusion eq.le)

/-- This atlas lift has the same underlying section at every point. -/
theorem originalH0ToAtlasSections_value (A : SpinHolomorphicAtlas E μ)
    (s : surfaceOriginalSpinH0 E μ hμ) (p : Y) :
    (originalH0ToAtlasSections E μ hμ A s) p = s.val p := by
  let O := surfaceOriginalSpinH0 E μ hμ
  have eq : O = spinAtlasH0Range E μ A := surfaceOriginalSpinH0_eq_range E μ hμ A
  let := A.fb
  let := A.vb
  let := A.ha
  let f := spinAtlasSectionInclusion E μ A
  let inj : Function.Injective f := fun _ _ h => ContMDiffSection.ext (fun q=>congrFun h q)
  exact congrFun (LinearEquiv.ofInjective_symm_apply f (h := inj) ((Submodule.inclusion eq.le) s)) p

variable [CompactSpace Y] [PreconnectedSpace Y]

/-- One-point finite jets separate the actual original spin sections in every
compatible holomorphic atlas. No bound on genus and no divisor-existence assumption. -/
theorem surfaceOriginalSpinH0_onePointJets_injective (A : SpinHolomorphicAtlas E μ) (p : Y) :
    let J := originalH0ToAtlasSections E μ hμ A
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∃ n, Function.Injective
      ((LinearMap.pi (fun i : Fin n => holomorphicLineSectionJet E p i.val)).comp J) := by
  have hJ : Function.Injective (originalH0ToAtlasSections E μ hμ A) := by
    intro s t h
    apply Subtype.ext
    funext q
    exact (originalH0ToAtlasSections_value E μ hμ A s q).symm.trans
      ((congrArg (fun S => S q) h).trans (originalH0ToAtlasSections_value E μ hμ A t q))
  let := A.fb
  let := A.vb
  let := A.ha
  obtain ⟨n,hn⟩ := holomorphicLineSection_onePointJets_injective E p
  exact ⟨n,hn.comp hJ⟩

end Spin
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalH0ToAtlasSections_value
#print axioms TwoAxisHelicoid.Paper.holomorphicLineSection_onePointJets_injective
#print axioms TwoAxisHelicoid.Paper.surfaceOriginalSpinH0_onePointJets_injective
