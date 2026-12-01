import TwoAxisHelicoid.PaperIntrinsicTorusSpin
import TwoAxisHelicoid.PaperQuadraticLineHolomorphicEquiv

/-! The actual spin Gauss sum equals the parity of the usual space of
holomorphic sections in the ORIGINAL prescribed holomorphic bundle atlas.
The comparison homeomorphism is proved holomorphic in that atlas from the
literal cotangent-valued square map; no replacement atlas is assumed here. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold Classical
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω μ)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
  (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
  (hsurj : Function.Surjective μ)

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
include hμ in
 theorem torusSpinSquareCoefficient_holomorphic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω (torusSpinSquareCoefficient L E μ) := by
  have hc := contMDiff_snd.comp ((torusCotangentToProduct_analytic L).comp hμ)
  exact (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).contDiff.contMDiff.comp hc

include hμ hbase hhom hsurj in
 theorem spinModel_original_holomorphic (χ : L.lattice →+ ZMod 2)
    (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
    (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
      ∀ v,G ⟨b,v⟩=⟨b,g v⟩)
    (hμG : ∀ v,μ (G v)=multiplierSpinCotangentMap L χ v) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm := by
  let Q:=multiplierQuadraticCoefficient L χ
  let P:=torusSpinSquareCoefficient L E μ
  have hQ:=multiplier_bundle_square_analytic L χ
  have hP:=torusSpinSquareCoefficient_holomorphic L E μ hμ
  have hQhom:=multiplierQuadraticCoefficient_homogeneous L χ
  have hPhom:=torusSpinSquareCoefficient_homogeneous L E μ hhom
  have hQsurj:=multiplierQuadraticCoefficient_surjective L χ
  have hPsurj:=torusSpinSquareCoefficient_fiber_surjective L E μ hbase hsurj
  have hPG : ∀ v,P (G v)=Q v := by
    intro v
    have h := congrArg (fun x : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from x.2) 1) (hμG v)
    change (show ℂ →L[ℂ] ℂ from (μ (G v)).2) 1=(show ℂ from v.2)^2
    change (show ℂ →L[ℂ] ℂ from (μ (G v)).2) 1=(show ℂ from v.2)^2*1 at h
    simpa only [mul_one] using h
  exact ⟨quadraticLineEquiv_holomorphic 𝓘(ℂ) (analyticMultiplierBundleCore L χ).Fiber E
      Q P hQ hP hQhom hPhom hQsurj hPsurj G hG hPG,
    quadraticLineEquiv_symm_holomorphic 𝓘(ℂ) (analyticMultiplierBundleCore L χ).Fiber E
      Q P hQ hP hQhom hPhom hQsurj hPsurj G hG hPG⟩

variable (χ : L.lattice →+ ZMod 2)
  (G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E)
  (hG : ∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
    ∀ v,G ⟨b,v⟩=⟨b,g v⟩)
  (hGhol : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G)
  (hGinv : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm)

omit [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
include hGhol hGinv in
 theorem spinTransportH0_mem_iff_original_atlas (S : ∀ b,E b) :
    S∈spinTransportH0 L χ E G hG ↔
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b => (⟨b,S b⟩ : Bundle.TotalSpace ℂ E)) := by
  constructor
  · rintro ⟨s,rfl⟩
    have h:=hGhol.comp s.contMDiff
    simpa only [Function.comp_def,spinModelFiberEquiv_total L χ E G hG,
      spinTransportSectionLinearMap,LinearMap.coe_mk,AddHom.coe_mk] using h
  · intro h
    have hh:=hGinv.comp h
    have hp : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b => (⟨b,spinModelPullbackSection L χ E G hG S b⟩ :
          (analyticMultiplierBundleCore L χ).TotalSpace)) := by
      simpa only [Function.comp_def,spinModelPullbackSection_total L χ E G hG] using hh
    let s : MultiplierAnalyticSection L χ:=⟨spinModelPullbackSection L χ E G hG S,hp⟩
    refine ⟨s,?_⟩
    funext b
    exact (spinModelFiberEquiv L χ E G hG b).apply_symm_apply (S b)

def spinTransportOriginalSectionEquiv :
    spinTransportH0 L χ E G hG ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ) ℂ ω E where
  toFun s:=⟨s.1,(spinTransportH0_mem_iff_original_atlas L E χ G hG hGhol hGinv s.1).mp s.2⟩
  invFun s:=⟨s,(spinTransportH0_mem_iff_original_atlas L E χ G hG hGhol hGinv s).mpr s.contMDiff⟩
  left_inv _s:=Subtype.ext rfl
  right_inv _s:=ContMDiffSection.ext (fun _ => rfl)
  map_add' _ _:=ContMDiffSection.ext (fun _ => rfl)
  map_smul' _ _:=ContMDiffSection.ext (fun _ => rfl)

include hμ hbase hhom hsurj in
 theorem actualSpinArf_eq_original_holomorphic_sections :
    actualSpinArf L E μ hμ.continuous hbase hhom hsurj=
      (-1:ℝ)^(Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E)) := by
  let ψ:=actualSpinCharacter L E μ hμ.continuous hbase hhom hsurj
  let F:=actualSpinModel L E μ hμ.continuous hbase hhom hsurj
  have hf:=actualSpinModel_linear L E μ hμ.continuous hbase hhom hsurj
  have hs:=actualSpinModel_square L E μ hμ.continuous hbase hhom hsurj
  obtain ⟨hol,inv⟩:=spinModel_original_holomorphic L E μ hμ hbase hhom hsurj ψ F hf hs
  have rank:Module.finrank ℂ (actualSpinH0 L E μ hμ.continuous hbase hhom hsurj)=
      Module.finrank ℂ (ContMDiffSection 𝓘(ℂ) ℂ ω E):=
    (spinTransportOriginalSectionEquiv L E ψ F hf hol inv).finrank_eq
  rw [actualSpinArf_eq_holomorphic_sections,rank]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModel_original_holomorphic
#print axioms TwoAxisHelicoid.Paper.spinTransportH0_mem_iff_original_atlas
#print axioms TwoAxisHelicoid.Paper.actualSpinArf_eq_original_holomorphic_sections
