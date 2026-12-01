import TwoAxisHelicoid.PaperMarkedWeierstrass
import TwoAxisHelicoid.PaperMarkedGaussDivisor

/-! Literal Lemma6.5: the full actual Gauss divisor, with the unique
choice J or -J on the same original surface and same original normal. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2200000

theorem paper_lemma_6_5 {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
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
    let h:=fun z=>immersionComplexCoefficient (paperMarkedCover J) z 2
    ∀ c : ℝ,NormalizedHeightCoefficient ht h c →
    ∀ a : ℝ,a∈Ioo (0:ℝ) 1 → (rhombicPeriodPair t ht).weierstrassP a=
      ((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ) →
    ∃! J' : OnePoint M ≃ₜ PeriodTorus (rhombicPeriodPair t ht),
      (J'=J ∨ J'=J.trans (Homeomorph.neg _)) ∧ GaussZeroPoleData t a ht (paperMarkedGauss N J') := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  intro t ht J zero hol inv f g mf mg rf rg h c form a ha root
  have hX:=paper_given_rhombic_cover_immersion standard.1.1 hS normal unit E hE ht J zero hol inv f g mf mg rf rg
  have actual (z : ℂ) (hz : z∉(rhombicPeriodPair t ht).lattice) :
      paperMarkedGauss N J z=immersionGaussMap (paperMarkedCover J) z := by
    obtain ⟨mem,cross⟩ := paper_given_marked_tangent hS unit E hE J zero hol inv z hz
    exact (oriented_map_weierstrass (hX.differentiable z hz) (hX.immersion z hz) (unit _ mem) cross).2
  apply paper_marked_gauss_unique_choice ht ha N J hX actual (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr form.1))
  intro z hz
  rw [root]
  exact form.2 z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_6_5
