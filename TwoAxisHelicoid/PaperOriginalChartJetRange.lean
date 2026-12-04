import TwoAxisHelicoid.PaperSpinEncodePoleSection

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle Module Function
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)]
variable (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (A : SpinHolomorphicAtlas E μ) (p : Y)

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem OriginalSpinPoleCharts.frame_nonzero [FiberBundle ℂ E] (B : OriginalSpinPoleCharts E p I) (i : I) (x : Y) :
    B.frame i x≠0 := by
  intro h
  have eq := B.frame_read i x
  rw [h,map_zero] at eq
  exact zero_ne_one eq

theorem spinTaylorCoefficient_eq_of_germ {g h : ℂ→ℂ} (germ : g=ᶠ[𝓝 (0:ℂ)] h) :
    spinTaylorCoefficient g=spinTaylorCoefficient h := by
  funext m
  exact congrArg (fun z : ℂ=>z/(m.factorial:ℂ)) (germ.iteratedDeriv_eq m)

/-- Exact comparison between the Taylor/overlap presentation and the actual
bounded-pole submodule of the original spin line, with both directions
preserving the entire germ of the marked analytic numerator. -/
theorem originalSpinCurve_chart_numerators [T1Space Y] :
    letI := A.fb
    ∀ (B : OriginalSpinPoleCharts E p I) (n : ℕ),
    (∀ f : I→ℂ→ℂ,(B.singleFiberSystem n).Coefficients () f →
      ∃ s : boundedPoleSpinSections E μ A p (B.chart B.mark) (B.frame B.mark) n,s.val=B.decode n f ∧ boundedSpinNumerator E μ A p (B.chart B.mark) (B.frame B.mark) n s=ᶠ[𝓝 (0:ℂ)] f B.mark) ∧
    (∀ s : boundedPoleSpinSections E μ A p (B.chart B.mark) (B.frame B.mark) n,∃ f : I→ℂ→ℂ,(B.singleFiberSystem n).Coefficients () f ∧ boundedSpinNumerator E μ A p (B.chart B.mark) (B.frame B.mark) n s=ᶠ[𝓝 (0:ℂ)] f B.mark ∧
      ∀ (i : I) (x : Y),x∈(B.chart i).source → x≠p → f i (B.chart i x)=B.power n i (B.chart i x)*B.scalar i x (s.val x)) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  intro B n
  let d := B.chart B.mark
  let u := B.frame B.mark
  let D := boundedPoleSpinSections E μ A p d u n
  let N := boundedSpinNumerator E μ A p d u n
  have nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0 := Eventually.of_forall fun z=>B.frame_nonzero E p B.mark (d.symm z)
  constructor
  · intro f coef
    obtain ⟨zero,reg,hol,pole⟩ := B.decode_pole_germ n f coef
    let s : D := ⟨B.decode n f,(boundedPoleSpinSections_mem E μ A p d u n _).mpr ⟨zero,reg,f B.mark,hol,pole⟩⟩
    exact ⟨s,rfl,boundedSpinNumerator_germ E μ A p d u n nz s _ hol pole⟩
  · intro s
    have reg := ((boundedPoleSpinSections_mem E μ A p d u n s.val).mp s.property).2.1
    obtain ⟨hg,eg⟩ := boundedSpinNumerator_spec E μ A p d u n s
    exact ⟨B.encode n s.val (N s),B.encode_section n s.val _ reg hg eg,(B.encode_center_germ n s.val _ eg).symm,
      B.encoded_away n s.val (N s)⟩

/-- The plane used in Montel deformation arguments equals the actual range
of the original spin bundle's linear Laurent-jet map. -/
theorem originalSpinCurve_chart_jet_range [T1Space Y] :
    letI := A.fb
    ∀ (B : OriginalSpinPoleCharts E p I) (n : ℕ),
    let d := B.chart B.mark
    let u := B.frame B.mark
    let J := boundedSpinPoleJetLinear E μ A p d u n (Eventually.of_forall (fun z=>B.frame_nonzero E p B.mark (d.symm z)))
    (B.singleFiberSystem n).LaurentPlane () B.mark (B.origin ▸ d.map_source B.center) n=LinearMap.range J := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  intro B n d u J
  obtain ⟨toOriginal,fromOriginal⟩ := originalSpinCurve_chart_numerators E μ A p B n
  ext z
  rw [spinVaryingCharts_laurent_plane_mem]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨s,_,germ⟩ := toOriginal f hf
    refine ⟨s,?_⟩
    exact congrArg (splitLaurentJet n) (spinTaylorCoefficient_eq_of_germ germ)
  · rintro ⟨s,rfl⟩
    obtain ⟨f,hf,germ,_⟩ := fromOriginal s
    exact ⟨f,hf,congrArg (splitLaurentJet n) (spinTaylorCoefficient_eq_of_germ germ.symm)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_chart_numerators
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_chart_jet_range

