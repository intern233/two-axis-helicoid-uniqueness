import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import TwoAxisHelicoid.PuncturedHeightInverseExterior

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology Bornology
open scoped Topology

/-- Every translated simple-pole height is a genuine coordinate on a full
exterior disk, with a cofinal two-sided holomorphic inverse. -/
theorem simple_pole_translated_exterior_inverse {W : ℂ → ℂ} (m : MeromorphicAt W 0)
    (o : meromorphicOrderAt W 0=(-1:ℤ)) (c : ℂ) :
    let H := fun z => W z+c
    ∃ K : ℂ → ℂ, Tendsto K (cobounded ℂ) (𝓝[≠] 0) ∧ Tendsto H (𝓝[≠] 0) (cobounded ℂ) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z) ∧
      ∀ᶠ w in cobounded ℂ, H (K w)=w ∧ AnalyticAt ℂ K w := by
  let H := fun z => W z+c
  have ca : AnalyticAt ℂ (fun _ : ℂ => c) 0 := analyticAt_const
  have hm : MeromorphicAt H 0 := m.add ca.meromorphicAt
  have below : meromorphicOrderAt W 0 < meromorphicOrderAt (fun _ : ℂ => c) 0 := by
    rw [o]
    exact lt_of_lt_of_le (by decide : ((-1:ℤ):WithTop ℤ) < 0) ca.meromorphicOrderAt_nonneg
  have order : meromorphicOrderAt H 0=(-(1:ℤ):WithTop ℤ) :=
    (meromorphicOrderAt_add_eq_left_of_lt ca.meromorphicAt below).trans o
  obtain ⟨f,k,_,ak,f0,k0,right,left,norm⟩ := meromorphic_pole_power_coordinate hm (n:=1) (by decide) order
  have norm' : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z=(f z)⁻¹ := by simpa using norm
  let K (w : ℂ) := k w⁻¹
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [k0] using ak.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
    · filter_upwards [right.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w eq nz
      exact fun h => nz (eq.symm.trans ((congrArg f h).trans f0))
  have nz : ∀ᶠ w in cobounded ℂ, w≠0 := by
    filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (1:ℝ)] with w hw eq
    norm_num [eq] at hw
  have invt : Tendsto (Inv.inv : ℂ→ℂ) (cobounded ℂ) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv₀_cobounded,nz.mono fun _ hn => inv_ne_zero hn⟩
  have Kt : Tendsto K (cobounded ℂ) (𝓝[≠] 0) := kt.comp invt
  have inverse : ∀ᶠ w in cobounded ℂ, H (K w)=w := by
    filter_upwards [Kt.eventually norm',tendsto_inv₀_cobounded.eventually right] with w eq good
    change H (k w⁻¹)=w
    rw [eq,good, inv_inv]
  have left' : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (H z)=z := by
    filter_upwards [norm',left.filter_mono nhdsWithin_le_nhds] with z eq l
    simp [K,eq,l]
  have far := punctured_height_tends_to_infinity_of_inverse ak k0 Kt inverse
  refine ⟨K,Kt,far,left',?_⟩
  filter_upwards [inverse,nz,tendsto_inv₀_cobounded.eventually ak.eventually_analyticAt] with w h hn an
  exact ⟨h,an.comp (analyticAt_id.inv hn)⟩

end TwoAxisHelicoid.Paper
