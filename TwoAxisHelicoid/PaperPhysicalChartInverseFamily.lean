import TwoAxisHelicoid.PaperPhysicalNormalThickening
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff Topology
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Every map of the real tangent plane into physical three-space has a
unit vector normal to its image. -/
theorem physical_linear_chart_has_unit_normal (A : ℂ →L[ℝ] H) (dim : Module.finrank ℝ H=3) :
    ∃ n : H, ‖n‖=1 ∧ ∀ v, inner ℝ (A v) n=0 := by
  let K := LinearMap.range A.toLinearMap
  have small : K ≠ ⊤ := by
    intro full
    have h := LinearMap.finrank_range_le A.toLinearMap
    change Module.finrank ℝ K ≤ Module.finrank ℝ ℂ at h
    rw [full,finrank_top,dim,Complex.finrank_real_complex] at h
    omega
  have nbot : Kᗮ≠⊥ := fun h=>small (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nbot
  refine ⟨‖u‖⁻¹ • u,?_,fun v => ?_⟩
  · simp [norm_smul, norm_ne_zero_iff.mpr nz]
  · rw [real_inner_smul_right,hu _ (show A v∈K from ⟨v,rfl⟩),mul_zero]

theorem uniform_constant_family_jets {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ι → G) (x : ι → D) {B : ℝ}
    (b : ∀ i, ‖v i‖ ≤ B) : UniformSmoothJetsAt (fun i _ => v i) x := by
  refine ⟨fun _ => contDiffAt_const,fun n => ?_⟩
  cases n with
  | zero => exact ⟨B,fun i => by simpa using b i⟩
  | succ n => exact ⟨0,fun i => by simp [iteratedFDeriv_succ_const]⟩

/-- Uniform local inverses of actual normally thickened surface charts. -/
theorem physical_charts_have_uniform_thick_inverse (W : ι → ℂ → H) (dim : Module.finrank ℝ H=3)
    (hw : UniformSmoothJetsAt W (fun _ => 0)) {c : ℝ} (cp : 0<c)
    (speed : ∀ i v, c*‖v‖ ≤ ‖fderiv ℝ (W i) 0 v‖) :
    ∃ (n : ι→H) (g : ι → H → ℂ × ℝ),
      (∀ i, ‖n i‖=1 ∧ ∀ v, inner ℝ (fderiv ℝ (W i) 0 v) (n i)=0) ∧
      let f := fun i (q : ℂ × ℝ) => W i q.1 + q.2 • n i
      UniformSmoothJetsAt f (fun _ => 0) ∧ UniformSmoothJetsAt g (fun i => W i 0) ∧
        ∀ i, g i (W i 0)=0 ∧ (g i ∘ f i) =ᶠ[𝓝 0] id ∧ (f i ∘ g i) =ᶠ[𝓝 (W i 0)] id := by
  choose n hu hn using fun i => physical_linear_chart_has_unit_normal (fderiv ℝ (W i) 0) dim
  choose e hform hnorm using fun i => orthogonal_normal_extension (fderiv ℝ (W i) 0) (n i)
    (hu i) (hn i) cp (speed i) dim
  let f := fun i (q : ℂ × ℝ) => W i q.1 + q.2 • n i
  let x := fun _ : ι => (0 : ℂ × ℝ)
  have b (i : ι) : ‖x i‖ ≤ 0 := by simp [x]
  have v := UniformSmoothJetsAt.fixed (ContinuousLinearMap.fst ℝ ℂ ℝ) (ContinuousLinearMap.fst ℝ ℂ ℝ).contDiff b
  have t := UniformSmoothJetsAt.fixed (ContinuousLinearMap.snd ℝ ℂ ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ).contDiff b
  have nj := uniform_constant_family_jets n x (fun i => (hu i).le)
  have wj : UniformSmoothJetsAt (fun i (q : ℂ × ℝ) => W i q.1) x :=
    UniformSmoothJetsAt.comp (f := fun _ => (Prod.fst : ℂ × ℝ → ℂ)) hw v
  have sj := (t.prodMk nj).postcomp (fun q : ℝ × H => q.1 • q.2) (contDiff_fst.smul contDiff_snd)
  have jf : UniformSmoothJetsAt f x := (wj.prodMk sj).postcomp (fun q : H × H => q.1 + q.2) (contDiff_fst.add contDiff_snd)
  have df (i : ι) : HasFDerivAt (f i) ((e i) : (ℂ × ℝ) →L[ℝ] H) (x i) := by
    have s := ((hw.smooth i).differentiableAt (by simp)).hasFDerivAt.comp (x i) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
    have ns := (((ContinuousLinearMap.id ℝ ℝ).smulRight (n i)).hasFDerivAt.comp (x i) (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt)
    have add := s.add ns
    change HasFDerivAt (fun q : ℂ × ℝ => W i q.1 + q.2 • n i) _ _
    apply add.congr_fderiv
    apply ContinuousLinearMap.ext
    intro q
    exact (hform i q).symm
  obtain ⟨g,jg,idg⟩ := uniform_local_inverse_jets f x e jf df b hnorm
  refine ⟨n,g,fun i => ⟨hu i,hn i⟩,jf,?_,?_⟩
  · simpa only [f,x,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using jg
  · simpa only [f,x,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using idg

#print axioms physical_charts_have_uniform_thick_inverse
end TwoAxisHelicoid.Paper
