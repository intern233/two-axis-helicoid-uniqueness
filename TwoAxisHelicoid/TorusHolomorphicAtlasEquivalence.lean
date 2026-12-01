import TwoAxisHelicoid.TorusBetweenAffine

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1300000

theorem TorusHolomorphic.contMDiff {L M : PeriodPair}
    {f : PeriodTorus L → PeriodTorus M} (hf : TorusHolomorphic L M f) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f := by
  intro q
  let e:=chartAt ℂ q
  have src : q∈e.source := mem_chart_source ℂ q
  obtain ⟨F,hol,eq⟩ := hf (e q)
  have he:=contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ q)) src
  have hF : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (e q) :=
    contMDiffAt_iff_contDiffAt.mpr hol.contDiffAt
  have hd:=(periodTorusProjection_contMDiff M).contMDiffAt.comp q (hF.comp q he)
  apply hd.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds src,(e.continuousAt src).eventually eq] with x hx hex
  change f x=periodTorusProjection M (F (e x))
  rw [hex,← periodTorus_chart_symm_eq_projection L q]
  exact congrArg f (e.left_inv hx).symm

theorem torusHolomorphic_iff_contMDiff {L M : PeriodPair} {f : PeriodTorus L → PeriodTorus M} :
    TorusHolomorphic L M f ↔ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f :=
  ⟨TorusHolomorphic.contMDiff,torusHolomorphic_of_contMDiff⟩

theorem periodTorus_neg_contMDiff (L : PeriodPair) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun q : PeriodTorus L => -q) := by
  apply TorusHolomorphic.contMDiff (L:=L) (M:=L)
  intro z
  exact ⟨fun w => -w,analyticAt_id.neg,Eventually.of_forall (fun _ => rfl)⟩

theorem periodTorusConjugation_neg (L : PeriodPair) (hL : ConjugationInvariantLattice L)
    (q : PeriodTorus L) : periodTorusConjugation L hL (-q)= -periodTorusConjugation L hL q := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  change periodTorusProjection L (conj (-z))= -periodTorusProjection L (conj z)
  rw [map_neg]
  rfl

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.TorusHolomorphic.contMDiff
#print axioms TwoAxisHelicoid.periodTorus_neg_contMDiff
