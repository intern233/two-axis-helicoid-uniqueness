import TwoAxisHelicoid.PaperSeparatedTrueAxesRegularizePuncturedCentralPlane
import TwoAxisHelicoid.PaperOneCoordinatePlaneForEveryTwoAxisBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff
/-- Every original rescaling admits an actual regular-limit atlas whose
singular set misses the punctured central plane with the specified normal. -/
def HasRegularCentralBlowdownEquator (s:PaperSurface)(m:E3):Prop:=
  ∀a:ℕ→ℝ,(∀i,0<a i)→Tendsto a atTop (𝓝 0)→
    ∃(φ:ℕ→ℕ)(P L:Set E3)(l:Ultrafilter ℕ)(A:BlowdownRegularAtlas s (a ∘ φ) l P L),
      StrictMono φ ∧ (l:Filter ℕ)≤atTop ∧
      (∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a (φ i) • coordinateToEuclidean (s.position q)∈V→
        surfaceCurvatureScale (fun p=>a (φ i) • s.position p) q≤B) ∧
      (∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a (φ i) • coordinateToEuclidean (s.position q)∈V) ∧
      (∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a (φ i) • coordinateToEuclidean (s.position q)∉V) ∧
      IsFlatBlowdownPlane A m 0 ∧ (∀x∈P,inner ℝ x m=0→x=0)

/-- The same central coordinate plane is regular off zero at every
original scale as soon as both true lines separate the marked end. -/
theorem separated_two_axis_end_has_one_regular_equator_on_all_scales
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (j:s.carrier≃ₜM)(jp:∀q,(j q).val=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)(atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (sx:RoundEndLineSeparatesAngularWindows d r {p:M|(p:E3)∈x1Axis})
    (sz:RoundEndLineSeparatesAngularWindows d r {p:M|(p:E3)∈x3Axis}):
    ∃k:Fin 3,HasRegularCentralBlowdownEquator s (EuclideanSpace.single k 1):=by
  obtain ⟨k,_,every⟩:=two_axes_no_fill_one_coordinate_plane_for_every_raw_blowdown s hs normal hS no horizontal vertical
  refine ⟨k,?_⟩
  intro a pos shr
  obtain ⟨φ,P,L,l,mono,_,_,origin,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a pos shr
  have sh:=shr.comp mono.tendsto_atTop
  have flat:=(every (a ∘ φ) sh finer A blow reg hits outside).1
  exact ⟨φ,P,L,l,A,mono,finer,reg,hits,outside,flat,
    separated_true_axis_windows_force_regular_punctured_central_plane s hs normal hS j jp d rp rr atlas target cofinal core atR
      finer sh A origin blow reg hits outside sx sz flat⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.HasRegularCentralBlowdownEquator
#print axioms TwoAxisHelicoid.Paper.separated_two_axis_end_has_one_regular_equator_on_all_scales
