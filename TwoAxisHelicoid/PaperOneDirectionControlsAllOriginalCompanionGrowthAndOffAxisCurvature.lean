import TwoAxisHelicoid.PaperFullFlatRawLevelsGiveUniformTwoAxisFlatteningInEveryOffAxisCone
import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperOriginalAxialConjugateGrowsUniformlySublinearlyAtAllSpatialInfinity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For the same true direction at all original scales, a linear bound on
one original axial companion suffices for actual uniform curvature and
normal flattening on each cone staying angularly away from the axis. -/
theorem one_true_direction_has_sublinear_original_companion_and_all_off_axis_flattening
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
      ∀B:ℝ,(∀p:s.carrier,|inner ℝ m (coordinateToEuclidean (Y p))|≤B*(1+‖X p‖))→
      (∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→|inner ℝ m (coordinateToEuclidean (Y p))|<ε*‖X p‖) ∧
      ∀κ>0,∀ε>0,∃r>0,∀p:s.carrier,r≤‖X p‖→κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→
        ‖X p‖*surfaceCurvatureScale s.position p<ε ∧ (‖N (X p)-m‖<ε ∨ ‖N (X p)+m‖<ε):=by
  intro X
  obtain ⟨m,axis,nlim,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  refine ⟨m,axis,nlim,?_⟩
  intro K Y R ck rc ru ro law B growth
  refine ⟨original_linear_axial_conjugate_growth_improves_to_uniform_sublinear_growth s hs normal hS no horizontal vertical axis all K Y R ck rc ru ro law growth,?_⟩
  intro κ kp ε ep
  have full:HasFullPuncturedFlatLevelsAtEveryOriginalScale s m:=by
    intro a ap sh
    obtain ⟨k,P,L,l,inc,_,_,org,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
    have sk:=sh.comp inc.tendsto_atTop
    obtain ⟨fp,conf⟩:=all (a ∘ k) sk finer A org blow reg hits outside
    obtain ⟨_,_,flat⟩:=linear_original_axial_companion_growth_forces_full_flat_raw_support s horizontal vertical finer sk A blow reg hits outside
      hs normal hS no axis fp conf K Y R ck rc ru ro law growth
    exact ⟨k,P,L,l,A,inc,finer,reg,hits,outside,flat⟩
  obtain ⟨_,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  exact full_regular_levels_on_all_scales_force_uniform_original_flattening_outside_every_axial_cone s un orth m full kp ep
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_true_direction_has_sublinear_original_companion_and_all_off_axis_flattening
