import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Metric Bornology
open scoped Topology

/-- A simple pole supplies mutually inverse holomorphic end germs at the
puncture and infinity, with the prescribed function as forward coordinate. -/
theorem simple_pole_reciprocal_inverse_chart {W : ℂ→ℂ} (mer : MeromorphicAt W 0)
    (ord : meromorphicOrderAt W 0=((-1:ℤ):WithTop ℤ)) :
    ∃ k : ℂ→ℂ, AnalyticAt ℂ k 0 ∧ k 0 = 0 ∧ deriv k 0 ≠ 0 ∧
    let K := fun w : ℂ => k w⁻¹
    Tendsto K (cobounded ℂ) (𝓝[≠] (0:ℂ)) ∧
      Tendsto W (𝓝[≠] (0:ℂ)) (cobounded ℂ) ∧
      (∀ᶠ w : ℂ in cobounded ℂ,AnalyticAt ℂ K w ∧ W (K w)=w) ∧
      (∀ᶠ z : ℂ in 𝓝[≠] (0:ℂ),K (W z)=z) := by
  obtain ⟨f,k,af,ak,f0,k0,right,left,power⟩ :=
    meromorphic_pole_power_coordinate mer (n:=1) (by decide) (by simpa using ord)
  let K := fun w : ℂ => k w⁻¹
  have kp : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s:=({0}ᶜ : Set ℂ))
    · filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z eq nz
      exact fun zero => nz (eq.symm.trans ((congrArg f zero).trans f0))
  have klim : Tendsto K (cobounded ℂ) (𝓝[≠] (0:ℂ)) := kp.comp tendsto_inv₀_cobounded'
  have Wlim : Tendsto W (𝓝[≠] (0:ℂ)) (cobounded ℂ) := tendsto_cobounded_of_meromorphicOrderAt_neg
    (by rw [ord]; exact_mod_cast (show (-1:ℤ)<0 by decide))
  have dk : deriv k 0 ≠ 0 := by
    intro dz
    have comp := ((k0 ▸ af.differentiableAt.hasDerivAt).comp 0 ak.differentiableAt.hasDerivAt)
    have ident : HasDerivAt (fun u : ℂ => u) (deriv f (k 0) * deriv k 0) 0 :=
      comp.congr_of_eventuallyEq (right.mono fun _ h => h.symm)
    simpa [dz] using ident.unique (hasDerivAt_id (0:ℂ))
  refine ⟨k,ak,k0,dk,klim,Wlim,?_,?_⟩
  · have inv0 : Tendsto (Inv.inv : ℂ→ℂ) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded
    filter_upwards [klim.eventually power,inv0.eventually right,inv0.eventually ak.eventually_analyticAt,
      eventually_cobounded_le_norm (E:=ℂ) 1] with w val inverse an far
    have wn : w≠0 := norm_pos_iff.mp (zero_lt_one.trans_le far)
    refine ⟨an.comp (analyticAt_id.inv wn),?_⟩
    change W (K w)=((f (k w⁻¹))^1)⁻¹ at val
    simpa only [inverse,pow_one,inv_inv] using val
  · filter_upwards [power,left.filter_mono nhdsWithin_le_nhds] with z p l
    simpa only [K,p,pow_one,inv_inv] using l

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.simple_pole_reciprocal_inverse_chart
