import TwoAxisHelicoid.PaperPuncturedSpinLineClassification
import TwoAxisHelicoid.PaperPuncturedQuadraticLineRegularity

/-! The compact extension of an arbitrary actual smooth spin line over the
punctured quotient torus. Smoothness is measured in the given source bundle
atlas and the genuine target cotangent atlas; the constructed equivalence
and its inverse are smooth and preserve the literal μ. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)
  (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
    (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1))
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1)
  (hhom : ∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).1.2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2))
  (hsurj : Function.Surjective μ)

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
  [∀ b,IsScalarTower ℝ ℂ (E b)] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
include hμ in
theorem puncturedSpinCoefficient_smooth :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (puncturedSpinCoefficient L E μ) := by
  have hc : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) 𝓘(ℂ) ω
      (fun v : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from v.2) 1) :=
    (torusCotangentToProduct_analytic L).snd.clm_apply contMDiff_const
  have hr : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun v : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from v.2) 1) := by
    intro v
    obtain ⟨ht,hd⟩ := contMDiffAt_iff.mp (hc v)
    exact contMDiffAt_iff.mpr ⟨ht,(hd.restrict_scalars ℝ).of_le le_top⟩
  exact hr.comp hμ

def HasSmoothPuncturedSpinExtension (χ : L.lattice →+ ZMod 2) : Prop :=
  ∃ G : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ Bundle.TotalSpace ℂ E,
    (∀ b,∃ g : PuncturedMultiplierFiber L χ b ≃ₗ[ℂ] E b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
    (∀ v,(μ (G v)).1=multiplierSpinCotangentMap L χ (puncturedMultiplierTotalHomeomorph L χ v).1) ∧
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm

include hμ hbase hhom hsurj in
theorem punctured_smooth_spin_extension_exists : ∃ χ,HasSmoothPuncturedSpinExtension L E μ χ := by
  let P := puncturedSpinCoefficient L E μ
  obtain ⟨χ,G,hG,hP,hsm,hsmi⟩ := punctured_smooth_quadratic_line_model_exists L E P
    (puncturedSpinCoefficient_homogeneous L E μ hhom)
    (puncturedSpinCoefficient_surjective L E μ hbase hsurj)
    (puncturedSpinCoefficient_smooth L E μ hμ)
  refine ⟨χ,G,hG,?_,hsm,hsmi⟩
  intro v
  apply torusCotangentTotal_ext_unit L
  · rw [hbase]
    obtain ⟨g,hg⟩ := hG v.1
    exact congrArg (fun w : Bundle.TotalSpace ℂ E => w.1.1) (hg v.2)
  · change P (G v)=puncturedMultiplierCoefficient L χ v*1
    rw [mul_one]
    exact hP v

omit [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
theorem smoothPuncturedSpinExtension_forget (χ : L.lattice →+ ZMod 2)
    (hχ : HasSmoothPuncturedSpinExtension L E μ χ) : HasPuncturedSpinModel L E μ χ := by
  obtain ⟨G,hG,hμG,_,_⟩ := hχ
  refine ⟨(puncturedMultiplierTotalHomeomorph L χ).symm.trans G,?_,?_⟩
  · intro b
    exact hG b
  · intro v
    exact hμG ((puncturedMultiplierTotalHomeomorph L χ).symm v)

include hμ hbase hhom hsurj in
theorem punctured_smooth_spin_extension_unique : ∃! χ,HasSmoothPuncturedSpinExtension L E μ χ := by
  obtain ⟨χ,hχ⟩ := punctured_smooth_spin_extension_exists L E μ hμ hbase hhom hsurj
  have hc : Continuous μ := hμ.continuous.subtype_mk (fun v => (μ v).2)
  obtain ⟨ψ,hψ,hu⟩ := punctured_spin_line_model_unique L E μ hc hbase hhom hsurj
  refine ⟨χ,hχ,?_⟩
  intro η hη
  exact (hu η (smoothPuncturedSpinExtension_forget L E μ η hη)).trans
    (hu χ (smoothPuncturedSpinExtension_forget L E μ χ hχ)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_smooth_spin_extension_exists
#print axioms TwoAxisHelicoid.Paper.punctured_smooth_spin_extension_unique
