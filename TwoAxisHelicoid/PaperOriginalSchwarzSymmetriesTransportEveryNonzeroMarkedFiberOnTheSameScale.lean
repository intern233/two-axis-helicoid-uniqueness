import TwoAxisHelicoid.PaperTwoPhysicalAxesFourIdealEndpoints
import TwoAxisHelicoid.PaperNonzeroMaterialSamplesHaveRoundIdealLabels
import TwoAxisHelicoid.PaperAllNonaxialIdealLabelsOffTheEquatorOccurAtTrueSingularAxisPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

/-- Transport an actual angular mark at a nonzero material point through
an original physical symmetry, retaining the identical scales and filter. -/
theorem physical_linear_symmetry_transports_a_nonzero_marked_fiber
    (s:PaperSurface){M:Set E3}(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (U:E3≃ₗᵢ[ℝ]E3)(h:M≃ₜM)(act:∀p:M,(h p:E3)=U (p:E3))(B:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (lim:∀w:RoundEndIdealCircle r,Tendsto (d ∘ h ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (w:ℂ)) (𝓝 (B w:ℂ)))
    {a:ℕ→ℝ}(pos:∀i,0<a i){l:Ultrafilter ℕ}(sh:Tendsto a (l:Filter ℕ) (𝓝 0))
    {x:E3}(xn:x≠0)(w:RoundEndIdealCircle r):
    let F:=materialLimitFiber l (fun i q=>a i • coordinateToEuclidean (s.position q)) (d ∘ j)
    (w:ℂ)∈F x → (B w:ℂ)∈F (U x):=by
  intro F mark
  obtain ⟨p,physical,angular⟩:=mark
  let q:=fun i=>j.symm (h (j (p i)))
  have jq(i:ℕ):j (q i)=h (j (p i)):=j.apply_symm_apply _
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact (γ:=j ∘ p) pos sh xn (by simpa only [Function.comp_apply,jp] using physical)
  have u:=U.continuous.continuousAt.tendsto.comp physical
  have read:=round_collar_action_carries_material_limit d h core target B lim (j ∘ p) far w angular
  refine ⟨q,u.congr' (Filter.Eventually.of_forall fun i=>?_),read.congr' (Filter.Eventually.of_forall fun i=>?_)⟩
  · change U (a i • coordinateToEuclidean (s.position (p i)))=a i • coordinateToEuclidean (s.position (q i))
    rw [map_smul,←jp,←jp,jq,act]
  · change d (h (j (p i)))=d (j (q i))
    rw [jq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_linear_symmetry_transports_a_nonzero_marked_fiber
