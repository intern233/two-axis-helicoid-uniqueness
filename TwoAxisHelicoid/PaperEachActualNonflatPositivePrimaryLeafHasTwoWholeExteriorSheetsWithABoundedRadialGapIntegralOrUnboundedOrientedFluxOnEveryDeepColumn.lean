import TwoAxisHelicoid.PaperOneGlobalPhysicalConjugateHeightOnAnActualNonflatPrimaryLeafGivesExponentiallyIntegrableGenuineFluxErrorsOnBothOfItsInterleavedExteriorLogarithmicQuadrants
import TwoAxisHelicoid.PaperTwoInterleavedHalfPlaneSheetsWithSignedPhysicalConjugatesSatisfyACoupledRadialSeparationAndColumnFluxAlternative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Interval
theorem each_actual_positive_primary_gap_leaf_has_two_whole_interleaved_sheets_on_which_radial_separation_is_integrable_or_the_two_oriented_physical_conjugates_have_unbounded_joint_column_flux
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃φ:E3→ℝ,ContinuousOn φ (D.atlas.leaf x) ∧ ∀T:ℝ,∀ε>0,∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧
      ∃Y Z:C(ℂ,E3),∃p q:ℝ,(p=1 ∨ p= -1) ∧ (q=1 ∨ q= -1) ∧
      (∀z,Y z∈D.atlas.leaf x ∧ Z z∈D.atlas.leaf x) ∧
      (∀z:ℂ,0<z.re → 0<z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ P (Z z)=P (Y z) ∧
        0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Z z) ∧ H (Z z)<H (Y z) ∧ H (Y z)<ε*R*Real.exp (z.re/2)) ∧
      ∀u v:ℝ,2<u → 2<v/k →
        let h:=fun z=>H (Y z)+H (Z z)
        (∃B:ℝ,∀b:ℝ,0≤b → (∫s in (0:ℝ)..b,h ⟨u+s,v⟩-h ((⟨u+s,v⟩:ℂ)+k • I))≤B) ∨
        ∀M:ℝ,∃z:ℂ,z.re=u ∧ 2<z.im/k ∧ M < |p*φ (Y z)+q*φ (Z z)|:=by
  intro P H
  obtain ⟨φ,cφ,both⟩:=on_the_two_whole_interleaved_exterior_quadrants_of_one_actual_positive_primary_leaf_the_same_global_conjugate_height_has_true_signed_logarithmic_flux_with_exponentially_integrable_errors D flat normal ws nz wh xr xp gap
  refine ⟨φ,cφ,?_⟩
  intro T ε ep
  obtain ⟨R,large,k,ak,Y,Z,C,cp,land,ord,flu⟩:=both T ε ep
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  obtain ⟨p,pp,fy⟩:=flu Y (by simp)
  obtain ⟨q,qp,fz⟩:=flu Z (by simp)
  refine ⟨R,large,k,ak,Y,Z,p,q,pp,qp,land,?_,?_⟩
  · intro z zx zy
    have h:=ord z zx zy
    refine ⟨(fy z zx zy).1,(fz z zx zy).1.trans (fy z zx zy).1.symm,?_⟩
    simpa only [Complex.real_smul] using h
  intro u v hu hv h
  apply interleaved_smooth_heights_with_two_signed_physical_conjugates_force_bounded_radial_separation_or_unbounded_joint_column_flux (H ∘ Y) (H ∘ Z) (φ ∘ Y) (φ ∘ Z) kn cp.le _ _ hu hv
  · intro z zx zy
    rw [Complex.real_smul]
    exact ⟨(ord z zx zy).1,(ord z zx zy).2.1,(ord z zx zy).2.2.1⟩
  · intro h t σ which z zx zy
    rcases which with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · obtain ⟨_,ag,sv,fx,fe⟩:=fy z zx zy
      exact ⟨H.contDiff.contDiffAt.comp z ag.contDiffAt,sv,fx,fe⟩
    · obtain ⟨_,ag,sv,fx,fe⟩:=fz z zx zy
      exact ⟨H.contDiff.contDiffAt.comp z ag.contDiffAt,sv,fx,fe⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_positive_primary_gap_leaf_has_two_whole_interleaved_sheets_on_which_radial_separation_is_integrable_or_the_two_oriented_physical_conjugates_have_unbounded_joint_column_flux
