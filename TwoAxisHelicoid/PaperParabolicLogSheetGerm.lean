import TwoAxisHelicoid.PaperParabolicLocalProjectionGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff RealInnerProductSpace

theorem parabolic_log_sheet_germ (L:Set E3) (P:E3→L[ℝ]ℂ) (m:E3) (Y:ℂ→E3) (cy:Continuous Y)
    (leaf:∀z,Y z∈L) {U:Set ℂ} (op:IsOpen U) (proj:∀z∈U,P (Y z)=Complex.exp z)
    {V:Set L} (home:IsLocalHomeomorphOn (fun p:L=>P (p:E3)) V) {z:ℂ} (zu:z∈U)
    (low:(⟨Y z,leaf z⟩:L)∈V) (yn:Y z≠0)
    (W:ℂ→E3) (cw:ContinuousAt W 0) (center:W 0=‖Y z‖⁻¹ • Y z)
    (stays:∀ᶠ u in 𝓝 0,‖Y z‖ • W u∈L) (G:ℂ→ℂ) (gc:G 0=0) (cg:ContinuousAt G 0)
    (inverse:(fun t=>P (W (G t)))=ᶠ[𝓝 0] (fun t=>Complex.exp t*P (W 0))):
    (fun t=>inner ℝ (Y (z+t)) m)=ᶠ[𝓝 0] (fun t=>‖Y z‖*inner ℝ (W (G t)) m):=by
  have gl:Tendsto G (𝓝 0) (𝓝 0):=by simpa only [gc] using cg.tendsto
  have add:Tendsto (fun t:ℂ=>z+t) (𝓝 0) (𝓝 z):=by simpa only [add_zero] using (continuous_const.add continuous_id).continuousAt (x:=(0:ℂ)) (f:=fun t=>z+t) |>.tendsto
  let R(t:ℂ):E3:=‖Y z‖ • W (G t)
  have base:‖Y z‖ • W 0=Y z:=by rw [center,smul_inv_smul₀ (norm_ne_zero_iff.mpr yn)]
  have tr:Tendsto R (𝓝 0) (𝓝 (Y z)):=by
    rw [←base]
    exact tendsto_const_nhds.smul (cw.tendsto.comp gl)
  have pr:(P ∘ (fun t=>Y (z+t)))=ᶠ[𝓝 0] P ∘ R:=by
    filter_upwards [add (op.mem_nhds zu),inverse] with t ut ht
    change P (Y (z+t))=P (‖Y z‖ • W (G t))
    rw [proj _ ut,map_smul,ht,Complex.exp_add]
    have eq:‖Y z‖ • P (W 0)=Complex.exp z:=by rw [←map_smul,base,proj z zu]
    change _=(‖Y z‖:ℂ)*(Complex.exp t*P (W 0))
    change (‖Y z‖:ℂ)*P (W 0)=Complex.exp z at eq
    rw [←eq];ring
  have equal:=parabolic_local_projection_germ P (leaf z) home low (cy.continuousAt.tendsto.comp add) tr
    (Eventually.of_forall (fun t=>leaf (z+t))) (gl stays) pr
  filter_upwards [equal] with t ht
  change Y (z+t)=‖Y z‖ • W (G t) at ht
  rw [ht];exact real_inner_smul_left _ _ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_log_sheet_germ
