import TwoAxisHelicoid.PaperTheFirstPositiveSideMaterialRadiusWhereTheDistanceCurvatureProductReachesAGivenThresholdIsAttainedAndItsEntireOpenInnerHalfBallObeysTheComplementaryPointwiseBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology

/-- The maximizer is taken on a compact positive-curvature superlevel.
Its comparison extends to all positive-curvature competitors in the
original compact window, including points below that superlevel. -/
theorem a_compact_one_sided_material_window_has_a_penalized_height_minus_reciprocal_curvature_maximizer_with_explicit_localization_and_all_competitor_comparison
    {M:Type*}[TopologicalSpace M](D:M→M→ℝ)(dc:∀p,Continuous (D p))(diag:∀p,D p p=0)
    (nonneg:∀x y,0≤D x y)(tri:∀x y z,D x z≤D x y+D y z)
    (h κ:M→ℝ)(hc:Continuous h)(kc:Continuous κ){V:Set M}(compact:IsCompact V)
    (p:M)(pin:p∈V){A ε ceiling:ℝ}(ap:0<A)(ep:0<ε)(kp:0<κ p)(above:∀u∈V,h u≤ceiling):
    let Δ:=ceiling-h p+A/κ p
    ∃z∈V,0<κ z ∧ A/κ z≤Δ ∧ D p z≤Δ/ε ∧
      ∀u∈V,0<κ u→h u-h z≤A/κ u-A/κ z+ε*D z u := by
  classical
  intro Δ
  have toll:0<A/κ p:=div_pos ap kp
  have dp:0<Δ:=by dsimp only [Δ];linarith only [toll,above p pin]
  let W:=V ∩ {u:M|A/Δ≤κ u}
  have closed:IsClosed {u:M|A/Δ≤κ u}:=isClosed_le continuous_const kc
  have co:IsCompact W:=compact.inter_right closed
  have inP:p∈W:=by
    refine ⟨pin,(div_le_iff₀ dp).mpr ?_⟩
    have le:A/κ p≤Δ:=by dsimp only [Δ];linarith only [above p pin]
    exact ((div_le_iff₀ kp).mp le).trans_eq (mul_comm _ _)
  let value:=fun u:M=>h u-A/κ u-ε*D p u
  have pos(u:M)(inside:u∈W):0<κ u:=(div_pos ap dp).trans_le inside.2
  have ct:ContinuousOn value W:=(hc.continuousOn.sub (continuousOn_const.div kc.continuousOn (fun u hu=>(pos u hu).ne'))).sub (continuousOn_const.mul (dc p).continuousOn)
  obtain ⟨z,zw,best⟩:=co.exists_isMaxOn ⟨p,inP⟩ ct
  have zp:=pos z zw
  have seed:value p≤value z:=best inP
  change h p-A/κ p-ε*D p p≤h z-A/κ z-ε*D p z at seed
  rw [diag,mul_zero,sub_zero] at seed
  have cz:=above z zw.1
  have room:A/κ z+ε*D p z≤Δ:=by dsimp only [Δ];linarith only [seed,cz]
  refine ⟨z,zw.1,zp,?_,?_,?_⟩
  · linarith only [room,mul_nonneg ep.le (nonneg p z)]
  · exact (le_div_iff₀ ep).mpr (by linarith only [room,div_pos ap zp,mul_comm ε (D p z)])
  · intro u uv up
    have val:value u≤value z:=by
      by_cases yes:u∈W
      · exact best yes
      have small:κ u<A/Δ:=lt_of_not_ge (fun ge=>yes ⟨uv,ge⟩)
      have deficit:Δ<A/κ u:=(lt_div_iff₀ up).mpr (by simpa only [mul_comm Δ] using (lt_div_iff₀ dp).mp small)
      change h u-A/κ u-ε*D p u≤h z-A/κ z-ε*D p z
      dsimp only [Δ] at deficit
      linarith only [deficit,above u uv,seed,mul_nonneg ep.le (nonneg p u)]
    change h u-A/κ u-ε*D p u≤h z-A/κ z-ε*D p z at val
    nlinarith only [val,mul_le_mul_of_nonneg_left (tri p z u) ep.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_one_sided_material_window_has_a_penalized_height_minus_reciprocal_curvature_maximizer_with_explicit_localization_and_all_competitor_comparison
