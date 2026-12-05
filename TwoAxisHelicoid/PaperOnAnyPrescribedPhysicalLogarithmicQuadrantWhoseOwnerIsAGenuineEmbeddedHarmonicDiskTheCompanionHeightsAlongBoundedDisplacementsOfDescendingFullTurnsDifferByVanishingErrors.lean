import TwoAxisHelicoid.PaperAnySpecifiedGlobalHarmonicDiskConjugateControlsTheExactFluxAndIntegrableCauchyRiemannErrorsOfEveryShallowTrueExteriorLogarithmicQuadrantOnItsLeaf
import TwoAxisHelicoid.PaperTheExactConormalEquationsOnAnUnwrappedMinimalGraphControlTheEntireDifferentialOfOnePhysicalConjugateByTheHeightGradientInEveryDirection
import TwoAxisHelicoid.PaperEveryBoundedRadialAndAngularDisplacementFromAMarkedTurnHasVanishingConjugateOscillationWhenTheGradientOnEachTurnIsControlledByItsDecreasingSeedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem the_prescribed_global_physical_conjugate_on_any_true_low_exterior_spiral_differs_by_a_vanishing_term_on_all_bounded_displacements_of_its_descending_turn_marks
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
    ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) →
    range (fun w:complexUnitDisk=>Z (w:ℂ))=D.atlas.leaf x →
    (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) →
    AnalyticOnNhd ℂ F complexUnitDisk → (∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w)) →
    ContinuousOn φ (D.atlas.leaf x) → ∀{R δ k C:ℝ},B<R → 0<δ → δ≤d → k≠0 → 0≤C →
    ∀Y:C(ℂ,E3),(∀z,Y z∈D.atlas.leaf x) →
      let m(i:ℕ):=H (Y ⟨0,k*(i:ℝ)⟩)
      Antitone m → (∀i,0≤ m i) → Tendsto m atTop (𝓝 0) →
      (∀z:ℂ,0<z.re → 0<z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<H (Y z) ∧
        H (Y z)<δ*R*Real.exp (z.re/2) ∧ H (Y z)≤C*Real.exp (z.re/2)*m ⌊z.im/k⌋₊) →
      ∀{S:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤S ∧ t i∈Icc (0:ℝ) 1) →
      Tendsto (fun i:ℕ=>φ (Y ⟨u i,k*((i:ℝ)+t i)⟩)-φ (Y ⟨0,k*(i:ℝ)⟩)) atTop (𝓝 0):=by
  intro P H
  obtain ⟨B,bp,d,dp,K,kp,flux⟩:=a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors D flat normal
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf Z F φ emb ran geo an rep cφ R δ k C br δp dd kn cp Y land m anti pos null all S u t bounds
  obtain ⟨σ,sg,law⟩:=flux x xr nf Z F φ emb ran geo an rep br δp dd kn Y land (fun z zr zi=>⟨(all z zr zi).1,(all z zr zi).2.1,(all z zr zi).2.2.1⟩)
  apply bounded_radial_and_fractional_turn_displacements_have_vanishing_companion_oscillation_for_a_smooth_quadrant_with_seed_dependent_directional_gradient_control (φ ∘ Y) (cφ.comp_continuous Y.continuous land) m pos anti null kn (mul_nonneg kp.le cp) _ u t bounds
  intro z zr zi
  obtain ⟨_,sv,fx,fy,grad,_,_⟩:=law z zr zi
  let h:=H ∘ Y
  let v:=φ ∘ Y
  let W:=Real.sqrt (1+((fderiv ℝ h z 1)^2+(fderiv ℝ h z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
  have wp:1≤W:=Real.one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  refine ⟨sv.differentiableAt (by simp),?_⟩
  intro w
  have est:=the_full_directional_derivative_of_a_physical_conjugate_on_a_log_graph_is_the_rotated_height_differential_divided_by_its_area_factor (fderiv ℝ h z) (fderiv ℝ v z) wp sg fx fy grad w
  apply est.2.trans
  have b:=mul_le_mul_of_nonneg_left (all z zr zi).2.2.2 kp.le
  exact mul_le_mul_of_nonneg_right (b.trans_eq (by ring)) (norm_nonneg w)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_prescribed_global_physical_conjugate_on_any_true_low_exterior_spiral_differs_by_a_vanishing_term_on_all_bounded_displacements_of_its_descending_turn_marks
