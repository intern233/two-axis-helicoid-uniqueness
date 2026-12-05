import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology
/-- A genuine material sample whose scaled position converges to a
nonzero point escapes every original compact set. -/
theorem nonzero_spatial_blowdown_samples_tendsto_cocompact
    {I:Type*}{M:Set E3}{l:Filter I}{a:I→ℝ}(ap:∀i,0<a i)
    (shr:Tendsto a l (𝓝 0)){γ:I→M}{x:E3}(xn:x≠0)
    (hit:Tendsto (fun i=>a i • (γ i:E3)) l (𝓝 x)):Tendsto γ l (cocompact M):=by
  have xp:0<‖x‖:=norm_pos_iff.mpr xn
  have high:∀ᶠ i in l,‖x‖/2<‖a i • (γ i:E3)‖:=hit.norm.eventually_const_lt (half_lt_self xp)
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K compact
  obtain ⟨b,bp,bd⟩:=((compact.image (continuous_subtype_val:Continuous (Subtype.val:M→E3))).isBounded).exists_pos_norm_le
  filter_upwards [high,shr.eventually_lt_const (div_pos (half_pos xp) bp)] with i large small
  intro inK
  have bound:=bd (γ i).val ⟨γ i,inK,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ap i)] at large
  exact (large.trans_le (mul_le_mul_of_nonneg_left bound (ap i).le)).not_ge ((lt_div_iff₀ bp).mp small).le

/-- Each escaping ultrafilter of actual points has a genuine angular
limit on the same round ideal circle. -/
theorem escaping_material_ultrafilter_has_round_ideal_label
    {I M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ){r:ℝ}
    (rad:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (l:Ultrafilter I)(γ:I→M)(far:Tendsto γ (l:Filter I) (cocompact M)):
    ∃u:RoundEndIdealCircle r,Tendsto (d ∘ γ) (l:Filter I) (𝓝 (u:ℂ)):=by
  have nr:Tendsto (fun i=>‖d (γ i)‖) (l:Filter I) (𝓝 r):=rad.comp far
  have mem:closedBall (0:ℂ) (r+1)∈l.map (d ∘ γ):=by
    change ∀ᶠ i in (l:Filter I),(d ∘ γ) i∈closedBall 0 (r+1)
    filter_upwards [nr.eventually_lt_const (by linarith:r<r+1)] with i hi
    exact mem_closedBall_zero_iff.mpr hi.le
  obtain ⟨u,_,lim⟩:=(isCompact_closedBall (0:ℂ) (r+1)).ultrafilter_le_nhds' (l.map (d ∘ γ)) mem
  have u0:Tendsto (d ∘ γ) (l:Filter I) (𝓝 u):=lim
  exact ⟨⟨u,tendsto_nhds_unique u0.norm nr⟩,u0⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonzero_spatial_blowdown_samples_tendsto_cocompact
#print axioms TwoAxisHelicoid.Paper.escaping_material_ultrafilter_has_round_ideal_label
