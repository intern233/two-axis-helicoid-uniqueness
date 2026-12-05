import TwoAxisHelicoid.PaperTheActualOneTurnHorizontalConjugateDisplacementOnTheExternalMaterialGraphIsBoundedByTheProductOfItsInitialSlopeAndItsActualSeparationSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem pointwise_common_radial_limits_on_sectors_joining_each_point_to_its_real_axis_share_one_global_normalization_at_every_initial_radius (f:ℂ→ℂ){U:Set ℂ}(un:U.Nonempty)(err:ℂ→ℝ)
    (sector:∀z∈U,∃v:ℂ,Tendsto (fun t:ℝ=>f ((z.re+t:ℝ):ℂ)) atTop (𝓝 v) ∧ ‖f z-v‖≤err z):
    ∃v:ℂ,Tendsto (fun t:ℝ=>f (t:ℂ)) atTop (𝓝 v) ∧ ∀z∈U,‖f z-v‖≤err z:=by
  have shift(x:ℝ)(v:ℂ)(h:Tendsto (fun t:ℝ=>f ((x+t:ℝ):ℂ)) atTop (𝓝 v)):Tendsto (fun t:ℝ=>f (t:ℂ)) atTop (𝓝 v):=by
    have tr:Tendsto (fun t:ℝ=>t-x) atTop atTop:=by
      refine tendsto_atTop.2 fun b=>?_ 
      filter_upwards [eventually_ge_atTop (b+x)] with t ht
      linarith
    simpa [Function.comp_def,add_sub_cancel] using h.comp tr
  obtain ⟨z,zu⟩:=un
  obtain ⟨v,limit,_⟩:=sector z zu
  have real:=shift _ _ limit
  refine ⟨v,real,?_⟩
  intro w wu
  obtain ⟨u,other,bound⟩:=sector w wu
  exact tendsto_nhds_unique (shift _ _ other) real ▸ bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.pointwise_common_radial_limits_on_sectors_joining_each_point_to_its_real_axis_share_one_global_normalization_at_every_initial_radius
