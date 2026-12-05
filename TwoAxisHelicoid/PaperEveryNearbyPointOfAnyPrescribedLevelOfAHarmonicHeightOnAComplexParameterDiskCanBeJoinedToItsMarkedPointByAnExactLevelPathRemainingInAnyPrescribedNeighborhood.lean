import TwoAxisHelicoid.PaperAllHeightPowerCharts
import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology unitInterval
/-- On one exact level, a harmonic height admits small true connecting paths
through each of its points, including zeros of its derivative. -/
theorem every_sufficiently_nearby_point_on_the_exact_level_of_a_harmonic_height_is_joined_to_its_given_mark_inside_any_prescribed_neighborhood
    (h:ℂ→ℝ){p:ℂ}(harm:HarmonicAt h p){U:Set ℂ}(near:U∈𝓝 p):
    ∀ᶠ z in 𝓝 p,h z=h p → JoinedIn (U ∩ {v:ℂ|h v=h p}) p z := by
  by_cases loc:IsLocalMax h p
  · have const:=harmonic_eventually_constant_at_local_max harm loc
    obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem near const)
    filter_upwards [ball_mem_nhds p rp] with z inside _
    exact ((convex_ball p r).isPathConnected ⟨p,mem_ball_self rp⟩).joinedIn p (mem_ball_self rp) z inside |>.mono sub
  obtain ⟨e,m,_,ps,ez,power⟩:=local_power_chart_of_harmonic_height h p (OpenPartialHomeomorph.refl ℂ) (mem_univ _) harm loc
  have et:(0:ℂ)∈e.target:=ez ▸ e.map_source ps
  have e0:e.symm 0=p:=by rw [←ez,e.left_inv ps]
  have back:ContinuousAt e.symm 0:=e.continuousAt_symm et
  have ok:∀ᶠ w:ℂ in 𝓝 0,w∈e.target ∧ e.symm w∈U ∧ h (e.symm w)=h p+(w^m).re:=by
    filter_upwards [e.open_target.mem_nhds et,back.tendsto.eventually (e0.symm ▸ near),back.tendsto.eventually (e0.symm ▸ power)] with w wt wu he
    exact ⟨wt,wu,by simpa only [e.right_inv wt,e0] using he⟩
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp ok
  have low:∀ᶠ z in 𝓝 p,e z∈ball (0:ℂ) r:=e.continuousAt ps (ez.symm ▸ ball_mem_nhds (0:ℂ) rp)
  filter_upwards [low,e.open_source.mem_nhds ps] with z zr zs level
  have power0:(e z^m).re=0:=by
    have hv:=(sub zr).2.2
    rw [e.left_inv zs,level] at hv
    linarith only [hv]
  let ray:=fun t:I=>(t:ℝ) • e z
  have rayin(t:I):ray t∈ball (0:ℂ) r:=by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (mem_ball_zero_iff.mp zr)
  have cr:Continuous ray:=continuous_subtype_val.smul continuous_const
  let f:=fun t:I=>e.symm (ray t)
  have cf:Continuous f:=e.continuousOn_symm.comp_continuous cr (fun t=>(sub (rayin t)).1)
  have beg:f 0=p:=by change e.symm ((0:ℝ) • e z)=p;rw [zero_smul,e0]
  have en:f 1=z:=by change e.symm ((1:ℝ) • e z)=z;rw [one_smul,e.left_inv zs]
  refine ⟨⟨⟨f,cf⟩,beg,en⟩,?_⟩
  intro t
  refine ⟨(sub (rayin t)).2.1,?_⟩
  change h (e.symm (ray t))=h p
  rw [(sub (rayin t)).2.2]
  have zero:((ray t)^m).re=0:=by
    change ((((t:ℝ):ℂ)*(e z))^m).re=0
    rw [mul_pow,←Complex.ofReal_pow,Complex.re_ofReal_mul,power0,mul_zero]
  rw [zero,add_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_nearby_point_on_the_exact_level_of_a_harmonic_height_is_joined_to_its_given_mark_inside_any_prescribed_neighborhood
