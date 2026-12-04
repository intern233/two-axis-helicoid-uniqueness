import TwoAxisHelicoid.PaperNoncoercivePhysicalProjectionSamples
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology
/-- Failure of properness of one complex projection forces a genuine
unit direction of the same spatially divergent sequence into its kernel.
The scalar primitive itself converges to a finite value on this sequence. -/
theorem physical_projection_has_kernel_limit {M:Set E3} (cm:IsClosed M) (Z:M→Fin 3→ℂ)
    (realPart:∀p k,(Z p k).re=p.val k) (a:Fin 3→ℂ)
    (bad:¬ Tendsto (fun p=>‖∑k,a k*Z p k‖) (cocompact M) atTop) :
    ∃u:ℕ→M,∃b:ℂ,∃v:Fin 3→ℂ, ‖v‖=1 ∧ (∑k,a k*v k)=0 ∧
      Tendsto (fun n=>‖(u n).val‖) atTop atTop ∧
      Tendsto (fun n=>∑k,a k*Z (u n) k) atTop (𝓝 b) ∧
      Tendsto (fun n=>‖Z (u n)‖⁻¹ • Z (u n)) atTop (𝓝 v) := by
  let L:(Fin 3→ℂ)→ℂ:=fun z=>∑k,a k*z k
  have cL:Continuous L:=continuous_finsetSum _ (fun k _=>continuous_const.mul (continuous_apply k))
  obtain ⟨p,b,escape,cv⟩:=physical_finite_cluster_of_noncoercive_scalar cm (L ∘ Z) bad
  have e:=complex_physical_vector_escapes Z realPart escape
  let D(n:ℕ):=‖Z (p n)‖⁻¹ • Z (p n)
  have inSphere : ∀ᶠ n in atTop,D n∈sphere (0:Fin 3→ℂ) 1 := by
    filter_upwards [e.eventually_gt_atTop 0] with n h
    rw [mem_sphere_zero_iff_norm]
    change ‖‖Z (p n)‖⁻¹ • Z (p n)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']
  obtain ⟨v,hv,φ,mon,lim⟩:=(isCompact_sphere (0:Fin 3→ℂ) 1).tendsto_subseq' inSphere.frequently
  refine ⟨p ∘ φ,b,v,mem_sphere_zero_iff_norm.mp hv,?_,escape.comp mon.tendsto_atTop,cv.comp mon.tendsto_atTop,lim⟩
  have lin (r:ℝ) (z:Fin 3→ℂ): L (r • z)=(r:ℂ)*L z := by
    simp [L,Finset.mul_sum,Complex.real_smul,mul_left_comm]
  have zero : Tendsto (fun n=>L (D n)) atTop (𝓝 0) := by
    have t:Tendsto (fun n=>(‖Z (p n)‖⁻¹:ℝ)) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp e
    have prod:=(continuous_ofReal.continuousAt.tendsto.comp t).mul cv
    simpa only [D,lin,comp_apply,ofReal_zero,zero_mul] using prod
  exact tendsto_nhds_unique (cL.continuousAt.tendsto.comp lim) (zero.comp mon.tendsto_atTop)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_projection_has_kernel_limit

