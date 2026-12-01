import TwoAxisHelicoid.PaperTorusCoverHarmonic
import TwoAxisHelicoid.HarmonicTorusC1Normalization

/-! A genuine biholomorphic parametrization of the geometric paper surface
gives the actual two-axis harmonic conformal immersion and its injective
descent. No analytic properties are assumed of the covering map. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1600000

theorem paper_geometric_cover_immersion {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) {L : PeriodPair} :
    letI:=S
    ∀ X : PuncturedPeriodTorus L ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉L.lattice,
      WithLp.ofLp (X ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=Xg z) →
    (∀ z∉L.lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉L.lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    TwoAxisHarmonicConformalImmersion L Xg := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation
  have charts:=paper_biholomorphic_immersion_charts hM hS normal unit X hX hi
  have h (z : ℂ) (hz : z∉L.lattice) := punctured_torus_cover_harmonic
    (Y:=fun q => WithLp.ofLp (X q:E3)) (X:=Xg) charts cover hz
  refine ⟨fun z hz => (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt ((h z hz).1 j))).differentiableAt,
    fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,fun z hz => (h z hz).2.2,?_,neg,conjugation⟩
  intro z hz k hk
  have hzk : z+k∉L.lattice := fun hh => hz (by simpa using L.lattice.sub_mem hh hk)
  rw [← cover (z+k) hzk,← cover z hz]
  have eq : (⟨periodTorusProjection L (z+k),fun h => hzk ((periodTorusProjection_eq_zero L (z+k)).mp h)⟩ : PuncturedPeriodTorus L)=
      ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩ :=
    Subtype.ext (periodTorusProjection_add_lattice L z k hk)
  rw [eq]

theorem paper_geometric_cover_injective {M : Set E3} {L : PeriodPair}
    (X : PuncturedPeriodTorus L ≃ₜ M) {Xg : ℂ → Fin 3 → ℝ}
    (cover : ∀ z,∀ hz : z∉L.lattice,
      WithLp.ofLp (X ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=Xg z)
    (hX : TwoAxisHarmonicConformalImmersion L Xg) : Function.Injective (harmonicTorusImmersion hX) := by
  have eq (q : PuncturedPeriodTorus L) : harmonicTorusImmersion hX q=WithLp.ofLp (X q:E3) := by
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.1
    have hp : periodTorusProjection L z=q.1 := hz
    have off : z∉L.lattice := fun h => q.2 (hp.symm.trans ((periodTorusProjection_eq_zero L z).mpr h))
    have qp : q=⟨periodTorusProjection L z,fun h => off ((periodTorusProjection_eq_zero L z).mp h)⟩ :=
      Subtype.ext hp.symm
    rw [qp,harmonicTorusImmersion_projection hX off,← cover z off]
  intro q r h
  rw [eq q,eq r] at h
  apply X.injective
  apply Subtype.ext
  exact congrArg coordinateToEuclidean h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_geometric_cover_immersion
#print axioms TwoAxisHelicoid.Paper.paper_geometric_cover_injective
