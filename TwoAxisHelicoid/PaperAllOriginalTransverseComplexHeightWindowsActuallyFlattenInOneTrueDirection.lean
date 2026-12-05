import TwoAxisHelicoid.PaperTheOriginalSurfaceFlattensOutsideEveryAxisConeAndEveryGenuineCompanionIsSublinear
import TwoAxisHelicoid.PaperEveryTransverseComplexHeightWindowHasUniformVanishingPhysicalTiltAndCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Away from the real infinite directions of the genuine complex height,
all distant points of the actual two-axis end have a common unoriented
limiting normal and vanishing rescaled curvature. This holds for every
physical primitive of the conjugate differential, up to any translation. -/
theorem all_transverse_complex_height_windows_of_the_nonfillable_surface_flatten
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
    ∀(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K→
      Continuous (coordinateToEuclidean ∘ R)→(∀q,‖coordinateToEuclidean (R q)‖=1)→
      (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)→
      (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)→
      (∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→|inner ℝ m (coordinateToEuclidean (Y p))|<ε*‖X p‖) ∧
      ∀C:ℝ,∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→
        |inner ℝ (X p) m|≤C*(1+|inner ℝ m (coordinateToEuclidean (Y p))|)→
        ‖X p‖*surfaceCurvatureScale s.position p<ε ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε):=by
  intro X
  obtain ⟨m,axis,nlim,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  refine ⟨m,axis,nlim,?_⟩
  obtain ⟨outside,sub⟩:=nonfillable_original_surface_has_unconditional_off_axis_flattening_and_sublinear_true_conjugates
    s hs normal hS no horizontal vertical axis (by intro a sh l finer S L A org blow reg hits out;exact (all a sh finer A org blow reg hits out).1)
  intro K Y R ck rc ru ro law
  have small:=sub K Y R ck rc ru ro law
  have unit:‖m‖=1:=by
    rcases axis with rfl|rfl
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [e1,norm_coord_sq];norm_num
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [e3,norm_coord_sq];norm_num
  exact ⟨small,sublinear_companion_forces_uniform_flattening_on_every_transverse_complex_height_window X (N ∘ X)
    (fun p=>inner ℝ m (coordinateToEuclidean (Y p))) (surfaceCurvatureScale s.position) m unit small outside⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_transverse_complex_height_windows_of_the_nonfillable_surface_flatten
