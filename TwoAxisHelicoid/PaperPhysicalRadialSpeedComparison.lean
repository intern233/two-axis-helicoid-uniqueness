import TwoAxisHelicoid.PaperActualPhysicalMetricJetLimit
import Mathlib.Analysis.Normed.Group.Uniform

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff

/-- On any fixed compact set physical radial speeds of the actual
parameters are eventually at most four times the limit radial speeds. -/
theorem physical_radial_speeds_eventually_le_four_times
    {ι:Type*} (l:Filter ι) {X:ι→ℂ→E3} {W:ℂ→E3} (T:E3→L[ℝ]ℝ)
    {K:Set ℂ} (kc:IsCompact K) (cw:ContinuousOn W K) (pos:∀z∈K,0<T (W z))
    (low:∀z∈K,∀v:ℂ,T (W z)*‖v‖≤‖fderiv ℝ W z v‖)
    (cv:TendstoUniformlyOn X W l K)
    (dc:TendstoUniformlyOn (fun j=>fderiv ℝ (X j)) (fderiv ℝ W) l K):
    ∀ᶠ j in l,∀z∈K,∀v:ℂ,‖fderiv ℝ (X j) z v‖/‖X j z‖≤4*(‖fderiv ℝ W z v‖/‖W z‖) := by
  rcases K.eq_empty_or_nonempty with ke|kn
  · subst K;simp
  obtain ⟨z0,h0,m0⟩:=kc.exists_isMinOn kn (T.continuous.comp_continuousOn cw)
  obtain ⟨z1,h1,m1⟩:=kc.exists_isMinOn kn cw.norm
  have cp:=pos z0 h0
  have bp:0<‖W z1‖:=norm_pos_iff.mpr (fun hz=>by have hp:=pos z1 h1;rw [hz,map_zero] at hp;exact (lt_irrefl _ hp))
  have app:=Metric.tendstoUniformlyOn_iff.mp cv (‖W z1‖/2) (by positivity)
  have diff:=Metric.tendstoUniformlyOn_iff.mp dc (T (W z0)) cp
  filter_upwards [app,diff] with j aj dj z hz v
  have clos:=aj z hz
  have dn:=dj z hz
  have zpos:0<‖W z‖:=bp.trans_le (m1 hz)
  have normc:‖W z‖≤2*‖X j z‖:=by
    have bridge:=norm_sub_norm_le (W z) (X j z)
    rw [←dist_eq_norm] at bridge
    have lm:‖W z1‖≤‖W z‖:=m1 hz
    linarith only [lm,clos,bridge]
  have pstage:0<‖X j z‖:=by linarith
  have dv:‖(fderiv ℝ (X j) z-fderiv ℝ W z) v‖≤‖fderiv ℝ W z v‖:=by
    apply ((fderiv ℝ (X j) z-fderiv ℝ W z).le_opNorm v).trans
    apply (mul_le_mul_of_nonneg_right _ (norm_nonneg v)).trans (low z hz v)
    rw [←dist_eq_norm,dist_comm]
    exact dn.le.trans (m0 hz)
  have der:‖fderiv ℝ (X j) z v‖≤2*‖fderiv ℝ W z v‖:=by
    change ‖fderiv ℝ (X j) z v-fderiv ℝ W z v‖≤_ at dv
    linarith [norm_sub_norm_le (fderiv ℝ (X j) z v) (fderiv ℝ W z v)]
  rw [show 4*(‖fderiv ℝ W z v‖/‖W z‖)=4*‖fderiv ℝ W z v‖/‖W z‖ from (mul_div_assoc ..).symm]
  apply (div_le_div_iff₀ pstage zpos).mpr
  calc
    _≤(2*‖fderiv ℝ W z v‖)*(2*‖X j z‖):=mul_le_mul der normc (norm_nonneg _) (by positivity)
    _= _:=by ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_radial_speeds_eventually_le_four_times
