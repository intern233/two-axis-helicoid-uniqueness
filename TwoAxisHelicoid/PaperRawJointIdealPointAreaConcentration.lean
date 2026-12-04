import TwoAxisHelicoid.PaperRawNoFillAllIdealArcsHaveInfiniteDensity
import TwoAxisHelicoid.PaperIdealPointSpatialCompactness
import TwoAxisHelicoid.PaperMarkedShellConcentrationSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- Each ideal boundary point occurs on every physical blowdown sphere as the
angular label of actual infinite physical area, simultaneously for every angular
and spatial neighborhood and for the chosen scale ultrafilter. -/
theorem raw_no_fill_every_ideal_point_has_spatial_concentration_on_every_sphere
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃j:s.carrier≃ₜM,(∀q,(j q).val=coordinateToEuclidean (s.position q)) ∧
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∀ u : ℂ, ‖u‖=r → ∀ {a:ℕ→ℝ}, (∀i,0<a i) → ∀l:Ultrafilter ℕ,
          Tendsto a (l:Filter ℕ) (𝓝 0) → ∀ρ:ℝ,0<ρ →
          ∃x:E3,‖x‖=ρ ∧ ∀V∈𝓝 u, x∈areaConcentrationSet
            (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ) := by
  let _:=S
  obtain ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,grow⟩:=
    raw_no_conformal_fill_forces_infinite_density_on_every_ideal_arc s hs normal hS no
  refine ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,?_⟩
  intro u hu a pos l shr ρ hp
  let mark (V:Set ℂ):Set s.carrier:={q|j q∈d.source ∧ d (j q)∈V}
  let F (V:Set ℂ):Set E3:=areaConcentrationSet (s.rescaledAreaFrom (mark V) a) (l:Filter ℕ)
  have mono:Monotone F:=fun _ _ incl=>(s.concentrationFrom_mono a l) (fun q h=>⟨h.1,incl h.2⟩)
  obtain ⟨x,hx,out⟩:=ideal_point_joint_spatial_compactness u (isCompact_sphere (0:E3) ρ) F
    (fun _=>areaConcentrationSet_closed _ _) mono (by
      intro V nv
      have large (t:ℝ)(ht:1<t)(C:ℝ):∀ᶠ H:ℝ in atTop, ENNReal.ofReal (C*H^2) <
          s.physicalRiemannianArea (mark V∩{q|‖coordinateToEuclidean (s.position q)‖∈Icc H (t*H)}):=by
        filter_upwards [grow u hu V nv t ht C] with H h
        convert h using 2
        ext q
        exact and_assoc
      obtain ⟨x,hx,occ⟩:=s.marked_sphere_contains_concentration (mark V) large pos l shr ρ hp
      exact ⟨x,mem_sphere_zero_iff_norm.mpr hx,occ⟩)
  exact ⟨x,mem_sphere_zero_iff_norm.mp hx,out⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_every_ideal_point_has_spatial_concentration_on_every_sphere
