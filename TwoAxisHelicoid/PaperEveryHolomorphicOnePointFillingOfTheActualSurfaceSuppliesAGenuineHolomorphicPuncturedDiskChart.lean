import TwoAxisHelicoid.PaperCoercivePrimitiveFillsOriginalAtlas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff
/-- A holomorphic one-point filling gives an actual end coordinate in the
specified surface atlas. In the chart at infinity the reciprocal of the
centered coordinate is holomorphic on the tail and escapes on the whole end. -/
theorem a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}{S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))→
    ∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=by
  let _:=S
  let _:=hS.1
  rintro ⟨T,man,incl⟩
  let _:=T
  let _:=man
  let e:=chartAt ℂ (OnePoint.infty:OnePoint M)
  have endIn:(OnePoint.infty:OnePoint M)∈e.source:=mem_chart_source _ _
  have tends:Tendsto (OnePoint.some:M→OnePoint M) (cocompact M) (𝓝 OnePoint.infty):=
    Filter.coclosedCompact_eq_cocompact (X:=M) ▸ OnePoint.tendsto_coe_infty
  have near:∀ᶠ q:M in cocompact M,(q:OnePoint M)∈e.source:=tends (e.open_source.mem_nhds endIn)
  let z:=fun q:M=>e (q:OnePoint M)-e OnePoint.infty
  have nz(q:M)(hq:(q:OnePoint M)∈e.source):z q≠0:=by
    intro eq
    exact OnePoint.coe_ne_infty q (e.injOn hq endIn (sub_eq_zero.mp eq))
  have hol:∀ᶠ q:M in cocompact M,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (fun p=>(z p)⁻¹) q:=by
    filter_upwards [near] with q hq
    have hc:ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e (q:OnePoint M):=contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) _) hq
    exact ((hc.comp q (incl q)).sub contMDiffAt_const).inv₀ (nz q hq)
  have lim:Tendsto z (cocompact M) (𝓝 0):=by
    simpa only [z,Function.comp_def,sub_self] using ((e.continuousAt endIn).tendsto.comp tends).sub (tendsto_const_nhds (x:=e OnePoint.infty))
  have zn:Tendsto (fun q=>‖z q‖) (cocompact M) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using lim.norm,near.mono (fun q hq=>norm_pos_iff.mpr (nz q hq))⟩
  have escape:Tendsto (fun q:M=>‖(z q)⁻¹‖) (cocompact M) atTop:=by simpa only [Function.comp_def,norm_inv] using tendsto_inv_nhdsGT_zero.comp zn
  obtain ⟨E,coord,_,_⟩:=(actual_escaping_scalar_gives_conformal_fill_and_pole hm hS (fun q=>(z q)⁻¹) hol escape).2
  exact ⟨E,coord⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate
