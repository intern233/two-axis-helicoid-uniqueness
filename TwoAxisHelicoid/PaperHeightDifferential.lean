import TwoAxisHelicoid.PaperGivenRhombicOrders
import TwoAxisHelicoid.PaperMarkedWeierstrass
import TwoAxisHelicoid.NormalizedHeightPeriods
import TwoAxisHelicoid.PaperHeightNegativeMarking

/-! Final-paper Definition-Lemma6.3 for ANY marking in Set-up6.2.
The coefficient is the original height-plus-Hodge differential, the
period classes are actual integral singular homology, and replacing the
marking by its negative leaves the original normal field unchanged. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2400000

theorem paper_definition_lemma_6_3 {M : Set E3} {p : ℝ}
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
    let X:=paperMarkedCover J
    let h:=fun z=>immersionComplexCoefficient X z 2
    ∃ c : ℝ,NormalizedHeightCoefficient ht h c ∧
      (∀ d,NormalizedHeightCoefficient ht h d → d=c) ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
        paperHeightDifferentialAmbient (N (coordinateToEuclidean (X z)))
          (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
          (I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-((Real.pi/t-(thetaEtaExpression t).re:ℝ):ℂ)))*v) ∧
      NormalizedHeightCoefficient ht
        (fun z=>immersionComplexCoefficient (paperMarkedCover (J.trans (Homeomorph.neg _))) z 2) (-c) ∧
      (normalizedHeightPeriod ht c ⟨2,(rhombicPeriodPair t ht).ω₁_mem_lattice⟩=-2*Real.pi*I*c/t ∧
       normalizedHeightPeriod ht c ⟨1+I*t,(rhombicPeriodPair t ht).ω₂_mem_lattice⟩=-Real.pi*I*c/t ∧
       normalizedHeightPeriod ht c ⟨2*I*t,rhombic_vertical_period_mem ht⟩=0) ∧
      ∀ z : ℂ,∀ γ : Path (periodTorusProjection (rhombicPeriodPair t ht) z)
        (periodTorusProjection (rhombicPeriodPair t ht) z),
      (∀ s,γ s≠0) → ∀ lift : C(unitInterval,ℂ),
      periodTorusProjection (rhombicPeriodPair t ht) ∘ lift=γ →
      ∀ path : PiecewiseComplexPath ((rhombicPeriodPair t ht).lattice:Set ℂ)ᶜ (lift 0) (lift 1),
      path.integral h=normalizedHeightPeriod ht c (integralTorusHomologyEquiv (rhombicPeriodPair t ht)
        (integralLoopHomologyClass (rhombicPeriodPair t ht) γ)) := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  intro t ht J zero hol inv f g mf mg rf rg X h
  have hX:=paper_given_rhombic_cover_immersion standard.1.1 hS normal unit E hE ht J zero hol inv f g mf mg rf rg
  have orders:=paper_given_rhombic_orders standard hS normal unit E hE J zero hol inv
  obtain ⟨c,form,unique⟩ := harmonic_height_unique ht hX orders.2.1
  refine ⟨c,form,unique,?_,paper_height_negative_marking ht J hX form,
    normalized_height_period_values ht c,?_⟩
  · intro z hz v
    obtain ⟨mem,cross⟩ := paper_given_marked_tangent hS unit E hE J zero hol inv z hz
    have actual:=(oriented_map_weierstrass (hX.differentiable z hz) (hX.immersion z hz) (unit _ mem) cross).1 v
    rw [actual]
    exact congrArg (fun a : ℂ=>a*v) (form.2 z hz)
  · intro z γ avoids lift hl path
    exact normalized_height_loop_period ht form z γ avoids lift hl path

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_lemma_6_3
