import TwoAxisHelicoid.PaperOriginalArcSimultaneouslyHasNonEquatorialRaysAndTiltedNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Failure to fill from the actual two-axis hypotheses forces every
ideal arc to contribute radially unbounded points of definite spatial
latitude and definite Gauss tilt on the same original surface. -/
theorem raw_nonfillable_two_axis_end_has_actual_nonequatorial_tilted_points_on_every_ideal_arc
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    :
    letI:=S
    ∃ j:s.carrier≃ₜM,(∀q,(j q:E3)=coordinateToEuclidean (s.position q)) ∧
    ∃ d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
      Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∃k:Fin 3,let m:E3:=EuclideanSpace.single k 1
        let X:=coordinateToEuclidean ∘ s.position
        ∀u:ℂ,‖u‖=r → ∀V∈𝓝 u,∃η>0,∃δ>0,∀B t:ℝ,r<t →
          ∃q:s.carrier,j q∈d.source ∧ d (j q)∈V ∧ ‖d (j q)‖<t ∧ B<‖X q‖ ∧
            η≤‖N (X q)-m‖ ∧ η≤‖N (X q)+m‖ ∧ δ≤|inner ℝ (‖X q‖⁻¹ • X q) m| := by
  let _:=S
  let _:=hS.1
  have ei:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=
    surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=coordinateToEuclidean (s.position q):=rfl
  obtain ⟨d,r,R,rp,rR,atlas,core,target,rad,cofinal⟩:=raw_nonfillable_surface_has_finite_modulus_collar ⟨s,hs⟩ hS no
  obtain ⟨k,eq⟩:=two_axis_no_fill_has_original_equatorial_cone_estimates s hs normal hS no horizontal vertical
  refine ⟨j,jp,d,r,R,rp,rR,atlas,core,target,rad,k,?_⟩
  apply actual_ideal_arcs_have_simultaneous_spatial_and_Gauss_excursions s hs normal hS j jp d rp rR atlas core target cofinal k
  intro ε ep
  obtain ⟨δ,dp,B,bp,control⟩:=eq ε ep
  exact ⟨δ,dp,B,bp,fun q large low=>(control q large low).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_two_axis_end_has_actual_nonequatorial_tilted_points_on_every_ideal_arc
