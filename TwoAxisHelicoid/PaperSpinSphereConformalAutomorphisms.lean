import TwoAxisHelicoid.PaperSpinRiemannSphereCharts
import TwoAxisHelicoid.PaperSpinSmoothMapViaCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinRiemannSphere
open Set Filter Function Topology Complex
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

def translate (a:ℂ):SpinRiemannSphere≃ₜSpinRiemannSphere:=(Homeomorph.addRight a).onePointCongr
theorem translate_finite (a z:ℂ):translate a (finite z)=finite (z+a):=rfl
theorem translate_infty (a:ℂ):translate a infinity=infinity:=rfl

theorem translate_pole_read (a:ℂ):
    pole ∘ translate a ∘ pole.symm =ᶠ[𝓝 (0:ℂ)] (fun w=>w/(1+a*w)):=by
  have nz:1+a*(0:ℂ)≠0:=by simp
  have c:Continuous (fun w:ℂ=>1+a*w):=continuous_const.add (continuous_const.mul continuous_id)
  filter_upwards [c.continuousAt.eventually_ne nz] with w den
  by_cases zero:w=0
  · subst w
    change plane (inversion (translate a (inversion (finite 0))))=_
    rw [inversion_zero,translate_infty,inversion_infty,plane_finite];simp
  · have nw:w⁻¹+a≠0:=by intro bad;apply den;field_simp at bad;linear_combination bad
    change plane (inversion (translate a (inversion (finite w))))=_
    rw [finite_inversion zero,translate_finite,finite_inversion nw,plane_finite]
    field_simp

/-- The translation of the finite complex plane extends holomorphically
across infinity, where its coordinate read is w/(1+aw). -/
theorem translate_hol (a:ℂ):ContMDiff Cp Cp ω (translate a):=by
  intro p
  cases p using OnePoint.rec with
  | coe z=>
    apply contMDiffAt_iff.mpr
    refine ⟨(translate a).continuous.continuousAt,?_⟩
    exact (show ContDiffAt ℂ ω (fun w:ℂ=>w+a) z from contDiffAt_id.add contDiffAt_const).contDiffWithinAt
  | infty=>
    apply contMDiffAt_iff.mpr
    refine ⟨(translate a).continuous.continuousAt,?_⟩
    have reg:ContDiffAt ℂ ω (fun w:ℂ=>w/(1+a*w)) 0:=
      contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by simp)
    exact (reg.congr_of_eventuallyEq (translate_pole_read a)).contDiffWithinAt

theorem inversion_hol:ContMDiff Cp Cp ω inversion:=by
  intro p
  have idread (f:ℂ→ℂ) {x:ℂ} (h:f=ᶠ[𝓝 x] id):ContDiffAt ℂ ω f x:=contDiffAt_id.congr_of_eventuallyEq h
  cases p using OnePoint.rec with
  | infty=>
    apply contMDiffAt_iff.mpr
    refine ⟨inversion.continuous.continuousAt,?_⟩
    have read:(plane ∘ inversion ∘ pole.symm)=id:=by funext z;change plane (inversion (inversion (finite z)))=z;rw [show ∀p,inversion (inversion p)=p from onePointComplexInv_involutive];rfl
    exact (idread _ (x:=0) (Filter.Eventually.of_forall (congrFun read))).contDiffWithinAt
  | coe z=>
    by_cases zero:z=0
    · subst z
      apply contMDiffAt_iff.mpr
      refine ⟨inversion.continuous.continuousAt,?_⟩
      have read:(pole ∘ inversion ∘ plane.symm)=id:=by funext z;change plane (inversion (inversion (finite z)))=z;rw [show ∀p,inversion (inversion p)=p from onePointComplexInv_involutive];rfl
      have h:ContDiffAt ℂ ω (pole ∘ inversion ∘ plane.symm) 0:=idread _ (Filter.Eventually.of_forall (congrFun read))
      change ContDiffWithinAt ℂ ω (↑(extChartAt Cp (inversion (finite 0))) ∘ inversion ∘ _) _ _
      rw [inversion_zero]
      exact h.contDiffWithinAt
    · apply contMDiffAt_iff.mpr
      refine ⟨inversion.continuous.continuousAt,?_⟩
      have read:(plane ∘ inversion ∘ plane.symm)=Inv.inv:=by funext u;exact (charts_cross u).1
      have h:ContDiffAt ℂ ω (plane ∘ inversion ∘ plane.symm) z:=(contDiffAt_id.inv zero).congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun read))
      change ContDiffWithinAt ℂ ω (↑(extChartAt Cp (inversion (finite z))) ∘ inversion ∘ _) _ _
      rw [finite_inversion zero]
      exact h.contDiffWithinAt

end TwoAxisHelicoid.Paper.SpinRiemannSphere
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.translate_hol
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.inversion_hol
