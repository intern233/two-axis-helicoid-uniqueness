import TwoAxisHelicoid.PaperMaterialDirectionsSeparateAlreadyOnOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff Topology
/-- At any ideal point of strictly negative sign an entire actual open
terminal window omits a fixed spatial cone about the positive material ray.
The reverse conclusion holds at every strictly positive ideal point. -/
theorem no_fill_opposite_signed_labels_avoid_uniform_original_polar_cones
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    let X:=coordinateToEuclidean ∘ s.position
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
      ∀w:RoundEndIdealCircle r,
        (g w<0 → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → δ≤dist (‖X q‖⁻¹ • X q) m) ∧
        (0<g w → ∃δ>0,∃B>0,∀q:s.carrier,B≤‖X q‖ → dist (d (j q)) (w:ℂ)<δ → δ≤dist (‖X q‖⁻¹ • X q) (-m)):=by
  intro X
  obtain ⟨m,g,u,v,axis,ct,gu,gv,all⟩:=no_fill_each_axial_material_label_has_the_sign_of_its_height
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  refine ⟨m,g,u,v,axis,ct,gu,gv,?_⟩
  intro w;constructor
  · intro neg;apply absent_material_direction_in_every_raw_blowdown_forces_original_separation s (d ∘ j) m (w:ℂ)
    intro a sh l finer P L A origin blow reg hits outside hw
    have en:=((all a sh finer A origin blow reg hits outside).2.2 1 zero_lt_one).2.2.1 w
    simp only [one_smul] at en
    exact neg.not_ge (en hw)
  · intro pos;apply absent_material_direction_in_every_raw_blowdown_forces_original_separation s (d ∘ j) (-m) (w:ℂ)
    intro a sh l finer P L A origin blow reg hits outside hw
    have en:=((all a sh finer A origin blow reg hits outside).2.2 1 zero_lt_one).2.2.2 w
    simp only [neg_smul,one_smul] at en
    exact pos.not_ge (en hw)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_opposite_signed_labels_avoid_uniform_original_polar_cones
