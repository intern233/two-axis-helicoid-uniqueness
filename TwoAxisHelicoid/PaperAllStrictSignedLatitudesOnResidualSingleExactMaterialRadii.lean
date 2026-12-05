import TwoAxisHelicoid.PaperEveryIdealAngleHasTheFullExactSignedOriginalLatitudeRange
import TwoAxisHelicoid.PaperResidualExactOriginalObservablesOnOneMaterialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Each radius in a single residual family carries all its signed
strict latitudes as exact values of real original points. -/
theorem no_fill_residual_material_radii_attain_every_strict_signed_spatial_latitude_exactly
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
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    ∃G:Set (RoundEndIdealCircle r),IsGδ G ∧ Dense G ∧ ∀w∈G,
      ∃n:E3,((0≤g w ∧ n=m) ∨ (g w≤0 ∧ n= -m)) ∧
        ∀t∈Ioo (0:ℝ) 1,HasExactOriginalScalarOnOneMaterialRadius s j d w N (fun y=>inner ℝ y.1 n) t:=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,fib⟩:=no_fill_every_single_ideal_angle_forces_all_exact_signed_original_latitudes
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  obtain ⟨G,gd,de,exactLevels⟩:=residual_ideal_angles_have_all_exact_intermediate_observables_on_their_single_material_radius
    s normal j jp d rp rr target u cofinal
  refine ⟨m,g,u,v,axis,ct,gu,gv,G,gd,de,?_⟩
  intro w gw
  obtain ⟨_,n,sign,_,levels,_⟩:=fib w
  obtain ⟨y,my,eq0⟩:=levels 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨q,mq,eq1⟩:=levels 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨n,sign,?_⟩
  intro t ht
  exact exactLevels w gw y q my mq _ (continuous_fst.inner continuous_const) t (eq0 ▸ ht.1) (eq1 ▸ ht.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_residual_material_radii_attain_every_strict_signed_spatial_latitude_exactly
