import TwoAxisHelicoid.PaperTorusCoverGerm
import TwoAxisHelicoid.PaperHolomorphicTangent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1700000

theorem paper_biholomorphic_cover_tangent {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) {L : PeriodPair} :
    letI:=S
    ∀ X : PuncturedPeriodTorus L ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → E3,
    (∀ z,∀ hz : z∉L.lattice,
      (X ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=Xg z) →
    ∀ z∉L.lattice,∀ v : ℂ,cross3 (N (Xg z)) (fderiv ℝ Xg z v)=fderiv ℝ Xg z (I*v) := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover z hz v
  obtain ⟨q,k,_,uk,eq⟩ := punctured_torus_cover_germ (Y:=fun q => (X q:E3)) (X:=Xg) cover hz
  let c:=chartAt ℂ q
  let F : ℂ → E3:=fun w => (X (c.symm w):E3)
  have hh := paper_biholomorphic_immersion_charts hM hS normal unit X hX hi c (chart_mem_atlas ℂ q)
    (z+k) (uk.symm ▸ c.map_source (mem_chart_source ℂ q))
  have dif : DifferentiableAt ℝ F (z+k) := by
    have h := (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hh.1 j))).differentiableAt
    exact coordinateToEuclidean.differentiableAt.comp (z+k) h
  have ht : HasFDerivAt (fun w : ℂ => w+k) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const k
  have hd := dif.hasFDerivAt.comp z ht
  have der : fderiv ℝ Xg z=fderiv ℝ F (z+k) := by
    rw [eq.fderiv_eq (𝕜:=ℝ)]
    change fderiv ℝ (F ∘ (fun w => w+k)) z=_
    rw [hd.fderiv]
    ext w
    simp
  have np : Xg z=(X (c.symm (z+k)):E3) := eq.self_of_nhds
  rw [np,der]
  exact paper_holomorphic_chart_tangent hS unit X hX c (chart_mem_atlas ℂ q)
    (z+k) (uk.symm ▸ c.map_source (mem_chart_source ℂ q)) v

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_biholomorphic_cover_tangent
