import TwoAxisHelicoid.PaperTranslatedHeightInverse
import TwoAxisHelicoid.PaperHeightAxisReality
import TwoAxisHelicoid.PaperExteriorGaussReparametrization

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bornology
open scoped Topology ComplexConjugate

/-- Fill the reciprocal coordinate and its actual inverse with nonsingular
holomorphic germs at zero. The same inverse K is used as at infinity. -/
theorem reciprocal_height_inverse_germs {W K : ℂ→ℂ} (mer : MeromorphicAt W 0)
    (order : meromorphicOrderAt W 0=(-1:ℤ)) (c : ℂ)
    (left : ∀ᶠ z in 𝓝[≠] (0:ℂ), K (W z+c)=z) :
    ∃ q k : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0=0 ∧ deriv q 0≠0 ∧ AnalyticAt ℂ k 0 ∧ k 0=0 ∧ deriv k 0≠0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), k (q z)=z) ∧ (∀ᶠ z in 𝓝 (0:ℂ), q (k z)=z) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), q z=(W z+c)⁻¹) ∧ (∀ᶠ z in 𝓝[≠] (0:ℂ), k z=K z⁻¹) := by
  let H := fun z => W z+c
  have ca : AnalyticAt ℂ (fun _ : ℂ=>c) 0 := analyticAt_const
  have below : meromorphicOrderAt W 0 < meromorphicOrderAt (fun _ : ℂ=>c) 0 := by
    rw [order]
    exact lt_of_lt_of_le (by decide : ((-1:ℤ):WithTop ℤ) < 0) ca.meromorphicOrderAt_nonneg
  have o : meromorphicOrderAt H 0=(-(1:ℤ):WithTop ℤ) :=
    (meromorphicOrderAt_add_eq_left_of_lt ca.meromorphicAt below).trans order
  obtain ⟨q,k,aq,ak,q0,k0,qk,kq,normal⟩ := meromorphic_pole_power_coordinate
    (show MeromorphicAt H 0 from mer.add ca.meromorphicAt) (n:=1) (by decide) o
  have n : ∀ᶠ z in 𝓝[≠] (0:ℂ), H z=(q z)⁻¹ := by simpa using normal
  have qd : DifferentiableAt ℂ q (k 0) := by rw [k0]; exact aq.differentiableAt
  have germ : q ∘ k =ᶠ[𝓝 (0:ℂ)] id := qk
  have prod := (deriv_comp 0 qd ak.differentiableAt).symm.trans (germ.deriv_eq.trans (deriv_id 0))
  rw [k0] at prod
  have kn : deriv k 0≠0 := fun eq => by rw [eq,mul_zero] at prod; exact zero_ne_one prod
  have qn : deriv q 0≠0 := fun eq => by rw [eq,zero_mul] at prod; exact zero_ne_one prod
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by simpa only [k0] using ak.differentiableAt.hasDerivAt.tendsto_nhdsNE kn
  refine ⟨q,k,aq,q0,qn,ak,k0,kn,kq,qk,n.mono (fun z hz => by rw [show W z+c=(q z)⁻¹ from hz,inv_inv]),?_⟩
  filter_upwards [kt.eventually left,kt.eventually n,qk.filter_mono nhdsWithin_le_nhds] with z inv h eq
  change K (H (k z))=k z at inv
  rw [h,eq] at inv
  exact inv.symm

/-- Reciprocity in the true exterior height coordinates descends without
any assumption on dg/g to the actual stereographic Gauss map of the
immersion in the reciprocal (punctured disk) height chart. -/
theorem actual_gauss_reciprocal_height_reflection {Y : ℂ→Fin 3 → ℝ} {K k : ℂ→ℂ}
    (ak : AnalyticAt ℂ k 0) (k0 : k 0=0) (kn : deriv k 0≠0)
    (same : ∀ᶠ z in 𝓝[≠] (0:ℂ), k z=K z⁻¹)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z)
    (reflected : ∀ᶠ w in cobounded ℂ, immersionGaussMap Y (K (conj w))*conj (immersionGaussMap Y (K w))=1) :
    (∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussMap (Y ∘ k) z=immersionGaussMap Y (k z)) ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖immersionGaussMap (Y ∘ k) (conj z)‖*‖immersionGaussMap (Y ∘ k) z‖=1 := by
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by simpa only [k0] using ak.differentiableAt.hasDerivAt.tendsto_nhdsNE kn
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussMap (Y ∘ k) z=immersionGaussMap Y (k z) := by
    filter_upwards [ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,kt.eventually reg,
      (ak.deriv.continuousAt.eventually_ne kn).filter_mono nhdsWithin_le_nhds] with w a y n
    exact immersionGaussMap_comp_holomorphic y a.differentiableAt.hasDerivAt n
  refine ⟨eq,?_⟩
  filter_upwards [eq,conjugation_tendsto_punctured_origin.eventually eq,same,conjugation_tendsto_punctured_origin.eventually same,
    tendsto_inv₀_nhdsNE_zero.eventually reflected] with w e ce k ck product
  rw [e,ce,k,ck]
  have n := congrArg norm product
  simpa only [map_inv₀,norm_mul,norm_conj,norm_one] using n

end TwoAxisHelicoid.Paper
