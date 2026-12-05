import TwoAxisHelicoid.PaperExteriorDiskOmissionForcesPositiveHarmonicBoundaryMass
import Mathlib.Analysis.Complex.ReImTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate
/-- The closed image of the actual complex height coordinate is the
entire closed vertical strip. Thus every finite value of the conjugate
height occurs as a limit over either physical face. -/
theorem disjoint_slab_boundaries_force_full_closed_complex_height_strip
    {H:ℂ→ℂ}{lo hi:ℝ}(an:AnalyticOnNhd ℂ H complexUnitDisk)
    (range:∀z∈complexUnitDisk,(H z).re∈Ioo lo hi)
    (disj:∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk →
      (∀z∈complexUnitDisk,0≤u z ∧ u z≤(H z).re-lo ∧ u z≤hi-(H z).re) →
      ∀z∈complexUnitDisk,u z=0):
    closure (H '' complexUnitDisk)=Complex.re ⁻¹' Icc lo hi:=by
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have order:=lt_trans (range 0 zero).1 (range 0 zero).2
  let s:=Real.pi/(hi-lo)
  have sp:0<s:=div_pos Real.pi_pos (sub_pos.mpr order)
  have span:s*(hi-lo)=Real.pi:=div_mul_cancel₀ _ (sub_ne_zero.mpr order.ne')
  let E:=fun w:ℂ=>Complex.exp ((s:ℂ)*I*(w-(lo:ℂ)))
  let P:=fun c:ℂ=>((Complex.log c)/((s:ℂ)*I))+(lo:ℂ)
  have nz:(s:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast sp.ne') I_ne_zero
  have local_inv(w:ℂ)(hw:w.re∈Ioo lo hi):0<(E w).im ∧ P (E w)=w:=by
    have angle:((s:ℂ)*I*(w-(lo:ℂ))).im=s*(w.re-lo):=by simp [mul_re,mul_im]
    have bet:0<s*(w.re-lo):=mul_pos sp (sub_pos.mpr hw.1)
    have top:s*(w.re-lo)<Real.pi:=by linarith only [span,mul_pos sp (sub_pos.mpr hw.2)]
    refine ⟨?_,?_⟩
    · dsimp only [E];rw [Complex.exp_im,angle];exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi bet top)
    · dsimp only [E,P]
      rw [Complex.log_exp (by rw [angle];linarith [Real.pi_pos]) (by rw [angle];exact top.le)]
      rw [mul_div_cancel_left₀ _ nz,sub_add_cancel]
  have open_inc:(Complex.re ⁻¹' Ioo lo hi) ⊆ closure (H '' complexUnitDisk):=by
    intro w hw
    have h:=local_inv w hw
    have dc:E w∈closure ((E ∘ H) '' complexUnitDisk):=disjoint_slab_boundaries_force_dense_exponential_height an range disj (E w) h.1
    have cp:ContinuousAt P (E w):=((continuousAt_clog (Or.inr h.1.ne')).div_const _).add continuousAt_const
    have inc:P '' ((E ∘ H) '' complexUnitDisk)⊆H '' complexUnitDisk:=by
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,(local_inv _ (range z hz)).2.symm⟩
    exact h.2 ▸ (closure_mono inc (mem_closure_image cp dc))
  refine le_antisymm (closure_minimal (fun _ hy=>?_) (isClosed_Icc.preimage Complex.continuous_re)) ?_
  · obtain ⟨z,hz,rfl⟩:=hy
    exact ⟨(range z hz).1.le,(range z hz).2.le⟩
  · rw [←closure_Ioo order.ne,Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re]
    exact closure_minimal open_inc isClosed_closure
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disjoint_slab_boundaries_force_full_closed_complex_height_strip
