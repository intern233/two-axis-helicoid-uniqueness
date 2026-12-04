import TwoAxisHelicoid.PaperRegularPlanarParametrizationInverse
import TwoAxisHelicoid.PaperSmoothPlaqueChordAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold
/-- A continuous mark lifting a smooth space map through a regular surface chart
is smooth in that chart. -/
theorem continuous_chart_lift_through_immersion_is_smooth {F:ℂ→ℂ} {Z W:ℂ→E3} {w:ℂ}
    (cf:ContinuousAt F w) (sz:ContDiffAt ℝ ∞ Z (F w)) (di:Injective (fderiv ℝ Z (F w)))
    (sw:ContDiffAt ℝ ∞ W w) (eq:Z ∘ F=ᶠ[𝓝 w] W):ContDiffAt ℝ ∞ F w:=by
  let D:=fderiv ℝ Z (F w)
  obtain ⟨Q,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr di)
  let P:=Q.toContinuousLinearMap
  have pd:P.comp D=ContinuousLinearMap.id ℝ ℂ:=by ext v;exact congrArg (fun T:ℂ→ₗ[ℝ]ℂ=>T v) left
  let G:=P ∘ Z
  let idL:=ContinuousLinearEquiv.refl ℝ ℂ
  have deriv:HasFDerivAt G (idL:ℂ→L[ℝ]ℂ) (F w):=by
    have h:=P.hasFDerivAt.comp (F w) (sz.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt G (P.comp D) (F w) at h
    rw [pd] at h;exact h
  have sg:ContDiffAt ℝ ∞ G (F w):=P.contDiff.contDiffAt.comp _ sz
  let e:=sg.toOpenPartialHomeomorph G deriv (by simp)
  have inside:F w∈e.source:=sg.mem_toOpenPartialHomeomorph_source deriv (by simp)
  have base:G (F w)=P (W w):=congrArg P eq.self_of_nhds
  have inv:ContDiffAt ℝ ∞ e.symm (P (W w)):=by rw [←base];exact sg.to_localInverse deriv (by simp)
  apply (inv.comp w (P.contDiff.contDiffAt.comp w sw)).congr_of_eventuallyEq
  filter_upwards [cf.preimage_mem_nhds (e.open_source.mem_nhds inside),eq] with z zo ze
  change F z=e.symm (P (W z))
  rw [←ze]
  exact (e.left_inv zo).symm

/-- A marked immersed spatial disk in an actual smooth immersed surface is open
in the source surface. This also holds at multiple ambient sheets. -/
theorem continuous_regular_material_disk_has_open_image
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Z:M→E3}
    (ambient:∀q:M,let e:=chartAt ℂ q;ContDiffAt ℝ ∞ (Z ∘ e.symm) (e q) ∧ Injective (fderiv ℝ (Z ∘ e.symm) (e q)))
    {f:ℂ→M} {U:Set ℂ} (op:IsOpen U) (cf:ContinuousOn f U)
    (reg:∀w∈U,ContDiffAt ℝ ∞ (Z ∘ f) w ∧ Injective (fderiv ℝ (Z ∘ f) w)):
    IsOpen (f '' U):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨w,hw,rfl⟩
  let q:=f w
  let e:=chartAt ℂ q
  have qe:q∈e.source:=mem_chart_source ℂ q
  let h:=e ∘ f
  let Y:=Z ∘ e.symm
  have fsc:=cf.continuousAt (op.mem_nhds hw)
  have hc:ContinuousAt h w:=(e.continuousAt qe).comp fsc
  have factor:Y ∘ h=ᶠ[𝓝 w] Z ∘ f:=by
    filter_upwards [fsc.preimage_mem_nhds (e.open_source.mem_nhds qe)] with z inE
    exact congrArg Z (e.left_inv inE)
  have hs:=continuous_chart_lift_through_immersion_is_smooth hc (ambient q).1 (ambient q).2 (reg w hw).1 factor
  have d:HasFDerivAt (Z ∘ f) ((fderiv ℝ Y (h w)).comp (fderiv ℝ h w)) w:=
    (((ambient q).1.differentiableAt (by simp)).hasFDerivAt.comp w (hs.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq factor.symm
  have inj:Injective (fderiv ℝ h w):=by
    intro u v same
    apply (reg w hw).2
    rw [d.fderiv]
    exact congrArg (fderiv ℝ Y (h w)) same
  let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective (fderiv ℝ h w).toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hd:HasFDerivAt h (L:ℂ→L[ℝ]ℂ) w:=(hs.differentiableAt (by simp)).hasFDerivAt
  let D:=hs.toOpenPartialHomeomorph h hd (by simp)
  have inside:w∈D.source:=hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have target:e q∈D.target:=D.map_source inside
  have inv:D.symm (e q)=w:=D.left_inv inside
  have near:ContinuousAt (D.symm ∘ e) q:=(D.symm.continuousAt target).comp (e.continuousAt qe)
  have conv:Tendsto (D.symm ∘ e) (𝓝 q) (𝓝 w):=inv ▸ near.tendsto
  filter_upwards [e.open_source.mem_nhds qe,(e.continuousAt qe).preimage_mem_nhds (D.open_target.mem_nhds target),
    conv (op.mem_nhds hw),conv (fsc.preimage_mem_nhds (e.open_source.mem_nhds qe))] with v ve vt hU hE
  refine ⟨D.symm (e v),hU,?_⟩
  apply e.injOn hE ve
  exact D.right_inv vt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_regular_material_disk_has_open_image
