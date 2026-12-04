import TwoAxisHelicoid.PaperPuncturedHalfspaceExhaustion
import TwoAxisHelicoid.PaperPhysicalLogRadiusExactTilt
import TwoAxisHelicoid.PaperCKMRArbitraryConformalChart
import TwoAxisHelicoid.PaperCKMRWeakComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff RealInnerProductSpace

private theorem no_min_of_strict_test {h B T F:ℂ→ℝ} {z:ℂ} (harm:HarmonicAt h z)
    (fa:AnalyticAt ℝ F z) (super:(Δ F) z≤0) (ta:AnalyticAt ℝ T z) (strict:0<(Δ T) z)
    (germ:B=ᶠ[𝓝 z] F) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    ¬IsLocalMin (fun w=>h w+ε*B w-δ*T w) z:=by
  intro mn
  have sm:IsLocalMin ((h+ε • F)-δ • T) z:=by
    filter_upwards [mn,germ] with w m e
    change h z+ε*B z-δ*T z≤h w+ε*B w-δ*T w at m
    change h z+ε*F z-δ*T z≤h w+ε*F w-δ*T w
    rwa [←e,←germ.self_of_nhds]
  have ha:=_root_.HarmonicAt.analyticAt harm
  have a:AnalyticAt ℝ ((h+ε • F)-δ • T) z:=(ha.add (analyticAt_const.mul fa)).sub (analyticAt_const.mul ta)
  have nonneg:=analytic_plane_laplacian_nonnegative_at_minimum a sm
  have f2:ContDiffAt ℝ 2 F z:=fa.contDiffAt
  have t2:ContDiffAt ℝ 2 T z:=ta.contDiffAt
  have h2:ContDiffAt ℝ 2 h z:=ha.contDiffAt
  have e2:ContDiffAt ℝ 2 (ε • F) z:=f2.const_smul ε
  have he2:ContDiffAt ℝ 2 (h+ε • F) z:=h2.add e2
  have dt2:ContDiffAt ℝ 2 (δ • T) z:=t2.const_smul δ
  rw [he2.laplacian_sub dt2,h2.laplacian_add e2,laplacian_smul ε f2,
    laplacian_smul δ t2,harm.2.self_of_nhds] at nonneg
  simp only [Pi.zero_apply,zero_add,smul_eq_mul] at nonneg
  linarith [mul_nonpos_of_nonneg_of_nonpos ep.le super,mul_pos dp strict]

/-- At a physical harmonic conformal immersion point, either active barrier
branch gives strict minimum comparison after the squared-radius perturbation. -/
theorem punctured_halfspace_local_minimum_impossible {X:ℂ→E3} {z:ℂ}
    (harm:HarmonicAt X z) (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (inj:Injective (fderiv ℝ X z)) (away:X z≠0)
    (branches:((puncturedHalfspaceExhaustion ∘ X)=ᶠ[𝓝 z] (fun w=> -Real.log ‖X w‖)) ∨
      (1<halfspaceHorizontalRadiusSq (X z) ∧ (puncturedHalfspaceExhaustion ∘ X)=ᶠ[𝓝 z]
        (fun w=>Real.log (halfspaceHorizontalRadiusSq (X w))-2*(X w 2)^2)))
    {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    ¬IsLocalMin (fun w=>X w 2+ε*puncturedHalfspaceExhaustion (X w)-δ*‖X w‖^2) z:=by
  let Y:=surfaceCartesianEquiv ∘ X
  let S:=fun w=>Y w ⬝ᵥ Y w
  obtain ⟨hy,⟨lengths,orth⟩⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (hy j)
  have sa:AnalyticAt ℝ S z:=(spatialDotBilinear.analyticAt_bilinear (Y z,Y z)).comp₂ ya ya
  have same:S=fun w=>‖X w‖^2:=by
    funext w
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  have pos:0<S z:=by rw [same];exact sq_pos_of_pos (norm_pos_iff.mpr away)
  have v1:fderiv ℝ X z 1≠0:=by
    intro hh
    exact one_ne_zero (inj (by simpa only [map_zero] using hh : fderiv ℝ X z 1=fderiv ℝ X z 0))
  have lt0:0<(Δ (fun w=>‖X w‖^2)) z:=by
    rw [(actual_radius_squared_and_log_laplacian_bound harm iso away).1]
    have := norm_pos_iff.mpr v1
    positivity
  rcases branches with near|⟨outside,far⟩
  · let r:=fun w=>Real.log ‖X w‖
    have eq:r=(1/2:ℝ) • (fun w=>Real.log (S w)):=by
      funext w
      change Real.log ‖X w‖=(1/2:ℝ)*Real.log (S w)
      rw [same,Real.log_pow]
      push_cast
      ring
    have ra:AnalyticAt ℝ r z:=by rw [eq];exact analyticAt_const.mul ((analyticAt_log pos).comp sa)
    have poslap:0≤(Δ r) z:=by
      change 0≤(Δ (fun w=>Real.log ‖X w‖)) z
      rw [physical_log_radius_laplacian_normal_tilt harm iso inj away]
      positivity
    have neg:(Δ (-r)) z≤0:=by
      rw [laplacian_neg]
      change -(Δ r) z≤0
      exact neg_nonpos.mpr poslap
    exact no_min_of_strict_test (hy 2) ra.neg neg (same ▸ sa) lt0 near ep dp
  · let C (j:Fin 3) := fun w=>(X w) j
    change (∑ i : Fin 3,(planePartial 1 (C i) z)^2)=(∑ i : Fin 3,(planePartial I (C i) z)^2) at lengths
    change (∑ i : Fin 3,planePartial 1 (C i) z * planePartial I (C i) z)=0 at orth
    simp only [Fin.sum_univ_three] at lengths orth
    obtain ⟨fa,super⟩:=conformal_ckmr_laplacian_le_neg_height_energy (x:=C 0) (y:=C 1) (h:=C 2)
      (hy 0) (hy 1) (hy 2) (by linarith [lengths]) (by linarith [orth])
      (by simpa only [halfspaceHorizontalRadiusSq,pow_two,C] using outside.le)
    have fs:=super.trans (by nlinarith only [sq_nonneg (planePartial 1 (C 2) z),sq_nonneg (planePartial I (C 2) z)] : -2*((planePartial 1 (C 2) z)^2+(planePartial I (C 2) z)^2)≤0)
    apply no_min_of_strict_test (hy 2) fa fs (same ▸ sa) lt0 _ ep dp
    simpa only [halfspaceHorizontalRadiusSq,C,pow_two,Function.comp_def] using far

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_halfspace_local_minimum_impossible
