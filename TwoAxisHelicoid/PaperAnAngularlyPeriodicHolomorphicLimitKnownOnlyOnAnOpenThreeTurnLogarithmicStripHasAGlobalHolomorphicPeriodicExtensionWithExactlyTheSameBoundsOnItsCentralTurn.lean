import Mathlib.Algebra.Order.ToIntervalMod
import TwoAxisHelicoid.PaperAnEntireAngularlyPeriodicHolomorphicFunctionOnTheLogarithmicCoverWithStrictlySubunitRadialGrowthAtBothEndsHasNoNonconstantMode
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology
/-- No infinite-angular-width material sheet is needed: an open overlap
on the two sides of one full turn suffices after taking a periodic limit. -/
theorem a_holomorphic_function_on_three_turns_with_matching_adjacent_turns_extends_to_an_entire_periodic_function_which_uses_only_its_central_turn
    (G:ℂ→ℂ){k:ℝ}(kp:0<k):
    let U: Set ℂ:={z|z.im∈Ioo (-k) (2*k)}
    let τ:ℂ:=(k:ℂ)*I
    DifferentiableOn ℂ G U → (∀z∈U,z+τ∈U → G (z+τ)=G z) →
    ∃F:ℂ→ℂ,Differentiable ℂ F ∧ Periodic F τ ∧ EqOn F G U ∧
      ∀z:ℂ,∃w:ℂ,w.re=z.re ∧ w.im∈Ico (0:ℝ) k ∧ F z=G w:=by
  intro U τ hol glue
  let p(z:ℂ):ℂ:=⟨z.re,toIcoMod kp 0 z.im⟩
  let F:=G ∘ p
  have uopen:IsOpen U:=isOpen_Ioo.preimage Complex.continuous_im
  have ti:τ.im=k:=by simp [τ]
  have tr:τ.re=0:=by simp [τ]
  have central(z:ℂ):(p z).im∈Ico (0:ℝ) k:=toIcoMod_mem_Ico' kp z.im
  have into(z:ℂ):p z∈U:=⟨by linarith only [(central z).1,kp],by linarith only [(central z).2,kp]⟩
  have id(z:ℂ)(inside:z.im∈Ico (0:ℝ) k):p z=z:=by
    apply Complex.ext
    · rfl
    · exact (toIcoMod_eq_self kp).mpr (by simpa using inside)
  have pp:Periodic p τ:=by
    intro z
    apply Complex.ext
    · change (z+τ).re=z.re;simp [tr]
    · change toIcoMod kp 0 (z+τ).im=toIcoMod kp 0 z.im
      rw [add_im,ti,toIcoMod_add_right]
  have per:Periodic F τ:=fun z=>congrArg G (pp z)
  have eq:EqOn F G U:=by
    intro z hz
    change G (p z)=G z
    change z.im∈Ioo (-k) (2*k) at hz
    by_cases h:z.im<0
    · have ins:(z+τ).im∈Ico (0:ℝ) k:=by rw [add_im,ti];constructor <;> linarith only [h,hz.1]
      rw [←pp z,id _ ins]
      exact glue z hz (id _ ins ▸ into (z+τ))
    · by_cases j:z.im<k
      · rw [id z ⟨le_of_not_gt h,j⟩]
      · have ins:(z-τ).im∈Ico (0:ℝ) k:=by rw [sub_im,ti];constructor <;> linarith only [le_of_not_gt j,hz.2]
        have back:=pp (z-τ)
        rw [sub_add_cancel] at back
        rw [back,id _ ins]
        have g:=glue (z-τ) (id _ ins ▸ into (z-τ)) (by rwa [sub_add_cancel])
        simpa only [sub_add_cancel] using g.symm
  refine ⟨F,?_,per,eq,fun z=>⟨p z,rfl,central z,rfl⟩⟩
  intro z
  let m:=toIcoDiv kp 0 z.im
  let v:ℂ:=m • τ
  have shift:z-v=p z:=by
    apply Complex.ext
    · simp [v,tr,p]
    · change (z-m • τ).im=toIcoMod kp 0 z.im
      rw [sub_im,show (m • τ).im=m • τ.im from map_zsmul Complex.imCLM.toLinearMap.toAddMonoidHom _ _,ti];rfl
  have member:z-v∈U:=by rw [shift];exact into z
  have trn:Continuous (fun w:ℂ=>w-v):=by fun_prop
  have agree:F=ᶠ[𝓝 z](fun w=>G (w-v)):=by
    filter_upwards [trn.continuousAt.eventually (uopen.mem_nhds member)] with w hw
    have e:=per.zsmul m (w-v)
    rw [show w-v+m • τ=w by dsimp [v];abel] at e
    exact e.trans (eq hw)
  have dz:DifferentiableAt ℂ G (z-v):=hol.differentiableAt (uopen.mem_nhds member)
  exact (dz.comp z (differentiableAt_id.sub_const v)).congr_of_eventuallyEq agree
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_function_on_three_turns_with_matching_adjacent_turns_extends_to_an_entire_periodic_function_which_uses_only_its_central_turn
