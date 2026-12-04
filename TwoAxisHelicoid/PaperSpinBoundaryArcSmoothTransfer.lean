import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes
import TwoAxisHelicoid.PaperSpinSurfaceArcAmbientParameter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spinArcRegular_of_read {γ:ℝ→Y} {t:ℝ} {L:Y→ℝ} (sγ:ContMDiffAt 𝓘(ℝ) Rp ∞ γ t)
    (sL:ContMDiffAt Rp 𝓘(ℝ) ∞ L (γ t)) (left:L ∘ γ =ᶠ[𝓝 t] id) : SmoothRegularSurfaceGerm γ t := by
  refine ⟨sγ,?_⟩
  let c:=chartAt ℂ (γ t)
  have src:γ t∈c.source:=mem_chart_source ℂ _
  let g:=c ∘ γ
  have sg:ContDiffAt ℝ ∞ g t:=((smoothSurfaceChart_at _ src).comp t sγ).contDiffAt
  have sl:ContDiffAt ℝ ∞ (L ∘ c.symm) (g t):=by
    have si:=smoothSurfaceChartInverse_at (γ t) (c.map_source src)
    have at0:c.symm (g t)=γ t:=c.left_inv src
    exact ((at0.symm ▸ sL : ContMDiffAt Rp 𝓘(ℝ) ∞ L (c.symm (g t))).comp (g t) si).contDiffAt
  have eq:(L ∘ c.symm) ∘ g =ᶠ[𝓝 t] id:=by
    filter_upwards [sγ.continuousAt (c.open_source.mem_nhds src),left] with x cx lx
    change L (c.symm (c (γ x)))=x
    rw [c.left_inv cx];exact lx
  intro z
  have dg:HasDerivAt g 0 t:=z ▸ (sg.differentiableAt (by simp)).hasDerivAt
  have dl:=((sl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dg).congr_of_eventuallyEq eq.symm
  have contra:=dl.unique (hasDerivAt_id t)
  simp at contra

variable {C:Set ℂ} {A:Set Y} {I:Type} {d:ℝ} {H:A ≃ₜ SpinSaddleCylinders I d ⊕ C}

theorem spinRightPatch_curve_regular {u:ℝ→ℂ} {γ:ℝ→A} {t:ℝ} (cγ:Continuous γ)
    (su:SmoothRegularSurfaceGerm u t) (patch:SpinPhysicalRightPatch A C d I H (γ t))
    (coord:∀v,∃z:C,H (γ v)=Sum.inr z ∧ z.1=u v) :
    SmoothRegularSurfaceGerm (fun v=>(γ v).1) t := by
  obtain ⟨z,F,G,hz,sf,sg,tr⟩:=patch
  obtain ⟨z0,h0,id0⟩:=coord t
  have zz:z=z0:=Sum.inr.inj (hz.symm.trans h0)
  have ix:z.1=u t:=(congrArg Subtype.val zz).trans id0
  have germ:∀ᶠ v in 𝓝 t,F (γ v).1=u v ∧ G (u v)=(γ v).1:=by
    filter_upwards [cγ.continuousAt tr] with v pv
    obtain ⟨b,hb,fb,gb⟩:=pv
    obtain ⟨a,ha,ax⟩:=coord v
    have bx:b.1=u v:=(congrArg Subtype.val (Sum.inr.inj (hb.symm.trans ha))).trans ax
    exact ⟨fb.trans bx,bx ▸ gb⟩
  obtain ⟨L,sL,lu⟩:=spinSurfaceArc_ambient_parameter su
  have sg':ContMDiffAt Rp Rp ∞ G (u t):=ix ▸ sg
  have γs:ContMDiffAt 𝓘(ℝ) Rp ∞ (fun v=>(γ v).1) t:=(sg'.comp t su.smooth).congr_of_eventuallyEq (germ.mono fun _ p=>p.2.symm)
  have F0:F (γ t).1=u t:=germ.self_of_nhds.1
  apply spinArcRegular_of_read γs ((F0.symm ▸ sL : ContMDiffAt Rp 𝓘(ℝ) ∞ L (F (γ t).1)).comp _ sf)
  filter_upwards [germ,lu] with v h hu
  change L (F (γ v).1)=v
  rw [h.1];exact hu

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRightPatch_curve_regular
