import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import TwoAxisHelicoid.PaperPrescribedCollarEveryIdealSphere

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold

/-- True unmarked area has a concentration point on every physical
sphere at shrinking scales when the prescribed structure cannot fill. -/
theorem nonfillable_original_surface_has_physical_concentration_on_every_sphere
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M} (induced:IsComplexStructureOf M N T)
    (noFill : letI := T
      ¬∃ U : ChartedSpace ℂ (OnePoint M), letI := U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M))
    {a:ℕ→ℝ} (posScale:∀i,0<a i) (l:Ultrafilter ℕ) (shr:Tendsto a (l:Filter ℕ) (𝓝 0)) :
    ∀ ρ:ℝ, 0<ρ → ∃y∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ), ‖y‖=ρ := by
  let _ := T
  let _ := induced.1
  have hm : IsEmbeddedMinimalPuncturedTorus M := ⟨s,hs⟩
  have ei : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) :=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M := ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier) : (j q).val = coordinateToEuclidean (s.position q) := rfl
  obtain ⟨d,r,R,rp,rr,atlas,_,target,_,cofinal⟩ := raw_nonfillable_surface_has_finite_modulus_collar hm induced noFill
  intro ρ pos
  have ru : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨y,yn,each⟩ := prescribed_collar_every_ideal_point_has_spatial_concentration_on_every_sphere
    s hs normal induced j jp d rp rr atlas target cofinal (r:ℂ) ru posScale l shr ρ pos
  refine ⟨y,?_,yn⟩
  have m : y∈areaConcentrationSet (s.rescaledAreaFrom univ a) (l:Filter ℕ) :=
    s.concentrationFrom_mono a l (subset_univ _) (each univ univ_mem)
  have eq : s.rescaledAreaFrom univ a = s.rescaledPhysicalArea a := by
    funext i V
    simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
  rwa [eq] at m

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillable_original_surface_has_physical_concentration_on_every_sphere
