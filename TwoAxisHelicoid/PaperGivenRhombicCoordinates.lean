import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.MarkedHarmonicImmersion
import TwoAxisHelicoid.HarmonicNullLift
import TwoAxisHelicoid.RhombicFixedLoci

/-! The coordinate map obtained from ANY specified rhombic marking of
the original compactification, with its actual physical reflections. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 1800000

def paperMarkedCover {M : Set E3} {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L) (z : ℂ) : Fin 3 → ℝ :=
  (J.symm (periodTorusProjection L z)).elim 0 (fun x : M=>WithLp.ofLp (x:E3))

theorem paper_marked_cover_reflections {M : Set E3} {t : ℝ} (ht : 0<t)
    (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht)) (f g : M ≃ₜ M)
    (mf : ∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3)))
    (mg : ∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3)))
    (rf : ∀ q,J (f.onePointCongr q)=rhombicHorizontalReflection ht (J q))
    (rg : ∀ q,J (g.onePointCongr q)=rhombicVerticalReflection ht (J q)) :
    (∀ z,paperMarkedCover J (conj z)=halfTurnX (paperMarkedCover J z)) ∧
    ∀ z,paperMarkedCover J (-z)=![-paperMarkedCover J z 0,paperMarkedCover J z 1,-paperMarkedCover J z 2] := by
  let Z : OnePoint M → Fin 3 → ℝ:=fun q=>q.elim 0 (fun x : M=>WithLp.ofLp (x:E3))
  have moveF (q : OnePoint M) : Z (f.onePointCongr q)=halfTurnX (Z q) := by
    cases q using OnePoint.rec with
    | infty => ext j; fin_cases j <;> simp [Z,halfTurnX]
    | coe x => exact mf x
  have moveG (q : OnePoint M) : Z (g.onePointCongr q)=halfTurnZ (Z q) := by
    cases q using OnePoint.rec with
    | infty => ext j; fin_cases j <;> simp [Z,halfTurnZ]
    | coe x => exact mg x
  have refl (z : ℂ) : J.symm (periodTorusProjection (rhombicPeriodPair t ht) (conj z))=
      f.onePointCongr (J.symm (periodTorusProjection (rhombicPeriodPair t ht) z)) := by
    apply J.injective
    rw [J.apply_symm_apply,rf,J.apply_symm_apply,rhombicHorizontalReflection_projection]
  have neg (z : ℂ) : J.symm (periodTorusProjection (rhombicPeriodPair t ht) (-z))=
      g.onePointCongr (f.onePointCongr (J.symm (periodTorusProjection (rhombicPeriodPair t ht) z))) := by
    apply J.injective
    rw [J.apply_symm_apply,rg,rf,J.apply_symm_apply,rhombicHorizontalReflection_projection,rhombicVerticalReflection_projection]
    simp
  constructor
  · intro z
    change Z (J.symm (periodTorusProjection _ (conj z)))=_
    rw [refl,moveF]
    rfl
  · intro z
    change Z (J.symm (periodTorusProjection _ (-z)))=_
    rw [neg,moveG,moveF]
    ext j
    fin_cases j <;> simp [halfTurnX,halfTurnZ,paperMarkedCover,Z]

theorem paper_given_rhombic_cover_immersion {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {t : ℝ} (ht : 0<t) (J : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht)),
    J OnePoint.infty=0 → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ∀ f g : M ≃ₜ M,
    (∀ x,WithLp.ofLp (f x:E3)=halfTurnX (WithLp.ofLp (x:E3))) →
    (∀ x,WithLp.ofLp (g x:E3)=halfTurnZ (WithLp.ofLp (x:E3))) →
    (∀ q,J (f.onePointCongr q)=rhombicHorizontalReflection ht (J q)) →
    (∀ q,J (g.onePointCongr q)=rhombicVerticalReflection ht (J q)) →
    TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) (paperMarkedCover J) := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  intro t ht J zero hol inv f g mf mg rf rg
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x : M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  have regular:=marked_harmonic_immersion_coordinates E (fun x : M=>WithLp.ofLp (x:E3)) 0 charts
    (compactifiedEndAtlas_isManifold E hE) J zero hol inv
  have refs:=paper_marked_cover_reflections ht J f g mf mg rf rg
  refine ⟨fun z hz=>(analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt ((regular z hz).1 j)).differentiableAt,
    fun z hz=>(regular z hz).1,fun z hz=>(regular z hz).2.1,fun z hz=>(regular z hz).2.2,?_,
    fun z _=>refs.2 z,fun z _=>refs.1 z⟩
  intro z _ k hk
  simp only [paperMarkedCover,periodTorusProjection_add_lattice _ z k hk]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_marked_cover_reflections
#print axioms TwoAxisHelicoid.Paper.paper_given_rhombic_cover_immersion
