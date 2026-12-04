import TwoAxisHelicoid.PaperFiniteFCSExcessEnergy
import TwoAxisHelicoid.PaperRadialCoverNegativeJacobiTest

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory Metric InnerProductSpace Laplacian Matrix
open scoped RealInnerProductSpace ContDiff Topology

/-- For an actual harmonic conformal disk omitting the spatial center, full stability bounds half its Jacobi density, weighted by the squared reciprocal radial metric density. Only one finite lifted radial ball needs to be compact. -/
theorem finite_radius_controls_physical_disk_jacobi_mass
    {r:ℝ} {X:ℂ→E3} (smooth:ContDiffOn ℝ ∞ X (cm1OpenDisk r))
    (harm:∀ z∈cm1OpenDisk r,HarmonicAt X z)
    (iso:∀ z∈cm1OpenDisk r,inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈cm1OpenDisk r,Injective (fderiv ℝ X z)) (away:∀ z∈cm1OpenDisk r,X z≠0)
    (D:ℂ→ℝ) {K:Set ℂ} (kc:IsCompact K) (ku:K⊆cm1OpenDisk r) {R:ℝ} (rp:0<R)
    (compact:IsCompact {z:ℂ|z∈cm1OpenDisk r ∧ D z≤2*R}) (inBall:∀ z∈K,D z≤R):
    let h:=fun z=>‖X z‖/‖fderiv ℝ X z 1‖
    let J:=jacobiPotentialDensity (surfaceCartesianEquiv ∘ X)
    (∀ z∈cm1OpenDisk r,∃ O∈𝓝 z,∀ x∈O,∀ y∈O,dist (D x) (D y)≤(2/h z)*dist x y) →
    (∀ v:ℂ→ℝ,ContDiff ℝ ∞ v→HasCompactSupport v→tsupport v⊆cm1OpenDisk r→0≤∫ z,planeGradientSq v z-J z*(v z)^2) →
    (∫ z in K,(h z)^2*((1/2)*J z))≤volume.real (cm1OpenDisk r:Set ℂ)*(8/R^2) := by
  let U:=cm1OpenDisk r
  let h:=fun z=>‖X z‖/‖fderiv ℝ X z 1‖
  let J:=jacobiPotentialDensity (surfaceCartesianEquiv ∘ X)
  let W:=fun z:ℂ=>(1/2)*J z
  have regular(z:ℂ)(hz:z∈U):AnalyticAt ℝ h z ∧ 0<h z:=harmonic_disk_reciprocal_density_analytic U.isOpen harm iso reg away hz
  have ch:ContinuousOn h U:=fun z hz=>(regular z hz).1.continuousAt.continuousWithinAt
  obtain ⟨cj,cl⟩:=harmonic_disk_radial_potentials_continuous smooth harm iso reg away
  have cw:ContinuousOn W U:=continuousOn_const.mul cj
  have gn(z:ℂ):0≤planeGradientSq h z:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have jn(z:ℂ):0≤J z:=by
    have dot(v:Fin 3→ℝ):0≤v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    exact add_nonneg (dot _) (dot _)
  have gh:ContinuousOn (planeGradientSq h) U:=fun z hz=>((((planePartial_analyticAt (regular z hz).1 1).continuousAt.pow 2).add ((planePartial_analyticAt (regular z hz).1 I).continuousAt.pow 2))).continuousWithinAt
  have order(z:ℂ)(hz:z∈U):-J z≤(Δ (fun w=>Real.log (h w))) z-W z:=by
    have low:=reciprocal_radius_disk_potential_dominates smooth harm iso reg away (c:=1/2) le_rfl ⟨z,hz⟩
    change -(1/2*J z)≤_ at low
    dsimp only [W]
    linarith
  dsimp only
  intro slope stable
  let V:=fun z=>planeGradientSq h z+h z^2*W z
  have cv:ContinuousOn V U:=gh.add ((ch.pow 2).mul cw)
  have nn(z:ℂ):0≤h z^2*W z:=mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (jn z))
  have mass:=finite_disk_weighted_potential_mass_bound U.isOpen (measure_ball_lt_top.ne) ch (fun z hz=>(regular z hz).2) cv
    (fun z _=>add_nonneg (gn z) (nn z)) slope (finite_fcs_retains_excess_potential U.isOpen regular cj cw cl order stable) kc ku rp compact inBall
  have iV:IntegrableOn V K:=(cv.mono ku).integrableOn_compact kc
  have iw:IntegrableOn (fun z=>h z^2*W z) K:=(((ch.pow 2).mul cw).mono ku).integrableOn_compact kc
  exact (setIntegral_mono_on iw iV kc.measurableSet (fun z _=>le_add_of_nonneg_left (gn z))).trans mass

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_radius_controls_physical_disk_jacobi_mass
