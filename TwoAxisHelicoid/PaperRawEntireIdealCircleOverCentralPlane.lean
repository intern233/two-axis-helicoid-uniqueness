import TwoAxisHelicoid.PaperRawJointIdealPointAreaConcentration
import TwoAxisHelicoid.PaperNonfillableOriginalSingularOrigin
import TwoAxisHelicoid.PaperActualIdealAreaSaturatesLeaf
import TwoAxisHelicoid.PaperClosedParallelConcentrationPlanes
import TwoAxisHelicoid.PaperRawConcentrationPlaneFoliation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
/-- Every ideal-circle angle occurs with infinite genuine original
area at EVERY point of the central concentration plane of a blowdown
with only the original possible singular point. No symmetry or marked
material seed is assumed. -/
theorem raw_no_fill_all_ideal_angles_concentrate_over_the_entire_central_plane
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    letI:=S
    ∃j:s.carrier≃ₜM,(∀q,(j q).val=coordinateToEuclidean (s.position q)) ∧
    ∃d:OpenPartialHomeomorph M ℂ,∃r R:ℝ,0<r ∧ r<R ∧ d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      IsCompact d.sourceᶜ ∧ d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R} ∧ Tendsto (fun p=>‖d p‖) (cocompact M) (𝓝 r) ∧
      ∃n:E3,‖n‖=1 ∧ ∀u:ℂ,‖u‖=r→∃J:Set ℝ,IsClosed J ∧ 0∈J ∧
        (∀y:E3,inner ℝ y n∈J ↔ ∀V∈𝓝 u,y∈areaConcentrationSet
          (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ)) ∧
        ∀y:E3,inner ℝ y n=0→∀V∈𝓝 u,y∈areaConcentrationSet
          (s.rescaledAreaFrom {q|j q∈d.source ∧ d (j q)∈V} a) (l:Filter ℕ):=by
  let _:=S
  obtain ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,each⟩:=
    raw_no_fill_every_ideal_point_has_spatial_concentration_on_every_sphere s hs normal hS no
  obtain ⟨n,H,un,_,_,support,_,planes⟩:=
    raw_no_conformal_fill_forces_complete_parallel_concentration_planes s hs normal hS no finer shr A iso regular hits outside
  have origin:=raw_no_fill_blowdown_singular_origin s hs normal hS no a A.positive shr regular
  let tag (V:Set ℂ):Set s.carrier:={q|j q∈d.source ∧ d (j q)∈V}
  refine ⟨j,jp,d,r,R,rp,rr,atlas,core,target,atR,n,un,?_⟩
  intro u hu
  let K:=fun V:Set ℂ=>areaConcentrationSet (s.rescaledAreaFrom (tag V) a) (l:Filter ℕ)
  let C:Set E3:=⋂V:Set ℂ,⋂(_h:V∈𝓝 u),K V
  have ch(z:E3):z∈C ↔ ∀V∈𝓝 u,z∈K V:=by simp [C]
  have closed:IsClosed C:=isClosed_iInter fun V=>isClosed_iInter fun _=>areaConcentrationSet_closed _ _
  have sphere(h:ℝ)(hp:0<h):∃z∈C,‖z‖=h:=by
    obtain ⟨z,hz,mass⟩:=each u hu A.positive l (shr.mono_left finer) h hp
    exact ⟨z,(ch z).mpr mass,hz⟩
  have all(y:E3)(cy:y∈C):y∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ):=by
    have first: y∈K univ:=(ch y).mp cy univ univ_mem
    have full: y∈areaConcentrationSet (s.rescaledAreaFrom univ a) (l:Filter ℕ):=
      s.concentrationFrom_mono a l (subset_univ (tag univ)) first
    have eq:s.rescaledAreaFrom univ a=s.rescaledPhysicalArea a:=by
      funext i V
      simp [PaperSurface.rescaledAreaFrom,PaperSurface.rescaledPhysicalArea]
    rwa [eq] at full
  have lay(x:E3)(cx:x∈C)(xn:x≠0)(y:E3)(yn:y≠0)(eq:inner ℝ y n=inner ℝ x n):y∈C:=by
    have off:x∉P:=fun hx=>xn (iso hx)
    have reg:x∈L \ P:=⟨actual_concentration_point_mem_limit finer outside (all x cx),off⟩
    have hh:inner ℝ x n∈H:=by
      change x∈{y:E3|inner ℝ y n∈H};rw [←support];exact all x cx
    have yy:y∈A.leaf x:=(planes x hh off).symm ▸ (show y∈{z:E3|inner ℝ z n=inner ℝ x n} \ P from
      ⟨eq,fun hy=>yn (iso hy)⟩)
    exact (ch y).mpr (actual_collar_angular_mass_saturates_entire_regular_leaf s hs j jp normal hS
      d atlas core rp target atR finer (shr.mono_left finer) A origin regular hits outside u reg ((ch x).mp cx) y yy)
  obtain ⟨J,closedJ,zeroJ,layers,central⟩:=closed_set_of_parallel_punctured_planes C closed n un sphere
    (fun x hx xn y eq yn=>lay x hx xn y yn eq)
  refine ⟨J,closedJ,zeroJ,?_,fun y hy=>(ch y).mp (central y hy)⟩
  intro y
  rw [←ch]
  change y∈{v:E3|inner ℝ v n∈J} ↔ y∈C
  rw [layers]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_fill_all_ideal_angles_concentrate_over_the_entire_central_plane
