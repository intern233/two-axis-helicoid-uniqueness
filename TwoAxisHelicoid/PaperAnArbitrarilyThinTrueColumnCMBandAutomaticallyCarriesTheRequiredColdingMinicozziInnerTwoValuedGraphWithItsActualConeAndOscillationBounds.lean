import TwoAxisHelicoid.PaperAtEveryNonzeroActualColumnItsOneOddMaterialMonodromyYieldsCompleteCMBandsOnOneOriginalDiskWithArbitraryThinnessAndAllFrontierPointsUniformlyFarAway
import TwoAxisHelicoid.OtherHalfFootTransverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
theorem a_sufficiently_thin_colding_minicozzi_band_on_the_physical_column_supplies_the_inner_two_valued_graph_with_the_required_cone_and_oscillation_bounds
    {r R α β:ℝ}{u:ℝ×ℝ→ℝ}(band:OtherHalfBand r R α β u)(outer:3*r≤R)(span:α+10*Real.pi≤β)
    {η:ℝ}(cone:η≤r)(osc:2*η≤40*otherHalfEpsS*r)
    (low:∀x∈Icc r R ×ˢ Icc α (β+2*Real.pi),|u x|≤η):
    OtherHalfTwoValuedGraph r ((α+β)/2-Real.pi) u:=by
  let θ:=(α+β)/2-Real.pi
  have pi:=Real.pi_pos
  have first:α≤θ:=by dsimp only [θ];linarith only [span,pi]
  have d: Icc r (3*r) ×ˢ Icc θ (θ+4*Real.pi)⊆Icc r R ×ˢ Icc α (β+2*Real.pi):=by
    intro x hx
    refine ⟨⟨hx.1.1,hx.1.2.trans outer⟩,first.trans hx.2.1,?_⟩
    have h:=hx.2.2;dsimp only [θ] at h;linarith only [h,span,pi]
  refine ⟨band.r_in_pos,band.continuousU.mono d,?_,?_,?_⟩
  · intro ρ hr φ hφ
    apply band.strictSep ρ ⟨hr.1,hr.2.trans outer⟩ φ ⟨first.trans hφ.1,?_⟩
    have h:=hφ.2;change φ≤(α+β)/2-Real.pi+2*Real.pi at h;linarith only [h,span,pi]
  · intro ρ hr φ hφ
    exact (low _ (d (show (ρ,φ)∈_ from ⟨hr,hφ⟩))).trans (cone.trans hr.1)
  · intro ρ hr φ hφ ρ' hr' φ' hφ'
    have l:=low _ (d (show (ρ,φ)∈_ from ⟨hr,hφ⟩))
    have h:=low _ (d (show (ρ',φ')∈_ from ⟨hr',hφ'⟩))
    exact (abs_sub _ _).trans (by linarith only [l,h,osc])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_sufficiently_thin_colding_minicozzi_band_on_the_physical_column_supplies_the_inner_two_valued_graph_with_the_required_cone_and_oscillation_bounds
