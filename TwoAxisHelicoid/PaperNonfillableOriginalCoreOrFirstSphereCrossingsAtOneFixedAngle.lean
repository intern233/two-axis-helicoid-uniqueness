import TwoAxisHelicoid.PaperFirstMergerArcsTrackOnePhysicalAndIdealLimit
import TwoAxisHelicoid.PaperNonfillableOriginalCoreOrEntireSingularBarrierWithOneAngle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold NNReal

/-- A genuinely nonfillable end either has uniform access to the original core, or its
first reconnection occurs on exact spheres with arbitrarily short crossings localized
both in space and at a single point of its actual, positive-radius ideal circle. -/
theorem nonfillable_original_core_or_first_merger_crossings_at_a_single_actual_ideal_angle
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(core:s.carrier){N:E3→E3}
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    let X:=coordinateToEuclidean ∘ s.position
    letI:=S
    (∃ε>0,∃B>0,∀R:ℝ,B≤R→∀q:s.carrier,‖X q‖<ε*R→q∈connectedComponentIn (X ⁻¹' ball 0 R) core) ∨
      ∃(j:s.carrier≃ₜM)(d:OpenPartialHomeomorph M ℂ)(r R:ℝ)(a:ℕ→ℝ)(D:FirstMergerRawBlowdown s core a)
        (u:RoundEndIdealCircle r), (∀q,(j q:E3)=X q) ∧ 0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
        IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧
        Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r) ∧
        Tendsto (fun i=>d (j (D.marks.attach i))) (D.l:Filter ℕ) (𝓝 (u:ℂ)) ∧
        ∀U∈𝓝 D.x,∀V∈𝓝 (u:ℂ),∀ε:ℝ≥0,0<ε→∀ᶠ i in (D.l:Filter ℕ),
          let Y:=fun q:s.carrier=>a i • X q
          let B:=Y ⁻¹' ball 0 1
          let C:=connectedComponentIn B core
          ∃γ:unitInterval→s.carrier,Continuous γ ∧ γ 0∈C ∧ γ 1∈B\closure C ∧
            (∀t,Y (γ t)∈U ∧ j (γ t)∈d.source ∧ d (j (γ t))∈V) ∧
            LipschitzWith ε (Y ∘ γ) ∧ ∃t,‖Y (γ t)‖=1:=by
  intro X
  let _:=S
  rcases original_core_access_or_real_first_merger_raw_blowdown s core with yes|⟨a,⟨D⟩⟩
  · exact Or.inl yes
  right
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have jp(q:s.carrier):(j q:E3)=X q:=rfl
  obtain ⟨d,r,R,rp,rr,hd,compact,target,lim,_⟩:=
    raw_nonfillable_surface_has_finite_modulus_collar (show IsEmbeddedMinimalPuncturedTorus M from ⟨s,hs⟩) hS no
  obtain ⟨u,far,arcs⟩:=D.short_crossing_arcs_carry_one_actual_ideal_point j jp d compact lim
  exact ⟨j,d,r,R,a,D,u,jp,rp,rr,hd,compact,target,lim,far,arcs⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillable_original_core_or_first_merger_crossings_at_a_single_actual_ideal_angle
