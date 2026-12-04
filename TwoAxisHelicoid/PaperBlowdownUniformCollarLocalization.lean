import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology
/-- Every actual material point in a blowdown region separated from the origin
is in any chosen outer end tail, uniformly along the shrinking scale. -/
theorem blowdown_points_away_from_origin_in_collar {M:Set E3} (d:OpenPartialHomeomorph M ℂ)
    (core:IsCompact d.sourceᶜ) {r R:ℝ}
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {ι:Type*} {a:ι→ℝ} {l:Filter ι} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    {η δ:ℝ} (ep:0<η) (dp:0<δ):
    ∀ᶠ i in l,∀p:M,η≤‖a i • (p:E3)‖→p∈d.source ∧ r<‖d p‖ ∧ ‖d p‖<r+δ:=by
  have U:∀ᶠ p:M in cocompact M,p∈d.source ∧ ‖d p‖<r+δ:=by
    apply Filter.Eventually.and _ (lim.eventually_lt_const (by linarith))
    simpa using core.compl_mem_cocompact
  obtain ⟨K,ck,h⟩:=Filter.mem_cocompact.mp U
  obtain ⟨b,bp,bd⟩:=((ck.image (continuous_subtype_val:Continuous (Subtype.val:M→E3))).isBounded).exists_pos_norm_le
  filter_upwards [shr.eventually_lt_const (div_pos ep bp)] with i hi
  intro p hp
  have outside:p∉K:=by
    intro pk
    have bound:=bd p.val ⟨p,pk,rfl⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos i)] at hp
    have too: a i*b<η:=(lt_div_iff₀ bp).mp hi
    exact (hp.trans_lt ((mul_le_mul_of_nonneg_left bound (pos i).le).trans_lt too)).false
  obtain ⟨inside,upper⟩:=h outside
  have dz:=d.map_source inside
  rw [target] at dz
  exact ⟨inside,dz.1,upper⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.blowdown_points_away_from_origin_in_collar
