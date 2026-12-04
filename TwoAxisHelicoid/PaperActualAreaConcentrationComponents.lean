import TwoAxisHelicoid.PaperNoncompactifiableAreaConcentration
import TwoAxisHelicoid.PaperNormalizedPhysicalComponentArea
import TwoAxisHelicoid.PaperLargeAreaManyComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold ENNReal

/-- Arbitrarily many distinct, actual connected components of a larger physical ball
meet its concentric half-radius ball. -/
def ManyPhysicalBallComponentsNear (s:PaperSurface) (a:ℕ→ℝ) (l:Filter ℕ) (x:E3):Prop:=
  ∃r:ℝ,0<r ∧ ∀ρ:ℝ,0<ρ→ρ≤r→∀k:ℕ,∀ᶠ j in l,
    let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
    ∃F:Finset (Set s.carrier),F.card=k ∧ ∀D∈F,∃p∈Z ⁻¹' ball x ρ,
      D=connectedComponentIn (Z ⁻¹' ball x (2*ρ)) p

theorem raw_regular_area_concentration_gives_many_components
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {a:ℕ→ℝ} (pos:∀j,0<a j) {l:Filter ℕ} {x:E3}
    (conc:x∈areaConcentrationSet (s.rescaledPhysicalArea a) l)
    (regular:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B):
    ManyPhysicalBallComponentsNear s a l x:=by
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨r,rp,bd⟩:=local_curvature_gives_uniform_physical_component_area s pos regular _ nc un orth
  refine ⟨r,rp,?_⟩
  intro ρ ep small k
  obtain ⟨b,bt,each⟩:=bd ρ ep small
  have big:=conc (ball x ρ) (ball_mem_nhds x ep)
  have fin:(k:ℝ≥0∞)*b<⊤:=ENNReal.mul_lt_top (by simp) bt
  filter_upwards [each,big.eventually (Ioi_mem_nhds fin)] with j mass high
  let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
  exact many_real_components_of_large_weighted_area s.physicalRiemannianArea
    (U:=Z ⁻¹' ball x ρ) (V:=Z ⁻¹' ball x (2*ρ)) (preimage_mono (ball_subset_ball (by linarith)))
    (fun p h=>mass p h) k high

/-- On every exact blowdown sphere, either genuine curvature is unbounded near one point,
or the original surfaces exhibit arbitrarily many separate connected pieces in all
small enough balls about that point. No axes or limiting lamination are inputs. -/
theorem raw_noncompactifiable_every_sphere_has_unbounded_curvature_or_many_actual_components
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} (pos:∀j,0<a j) {l:Ultrafilter ℕ} (shrinks:Tendsto a (l:Filter ℕ) (𝓝 0)):
    ∀r:ℝ,0<r→∃x:E3,‖x‖=r ∧ x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) ∧
      ((∀V∈𝓝 x,∀B:ℝ,∀ᶠ j in (l:Filter ℕ),∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V ∧
          B<surfaceCurvatureScale (fun q=>a j • s.position q) p) ∨ ManyPhysicalBallComponentsNear s a (l:Filter ℕ) x):=by
  intro r rp
  obtain ⟨x,dist,conc⟩:=raw_area_concentration_on_every_sphere_of_no_conformal_fill s hs normal hS no pos l shrinks r rp
  refine ⟨x,dist,conc,?_⟩
  by_cases ok:∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B
  · exact Or.inr (raw_regular_area_concentration_gives_many_components s hs normal pos conc ok)
  · left
    intro V near B
    apply (Ultrafilter.frequently_iff_eventually (f:=l)).mp
    by_contra h
    apply ok
    refine ⟨V,near,B,?_⟩
    rw [Filter.Frequently,not_not] at h
    filter_upwards [h] with j hj p inside
    exact le_of_not_gt (fun gt=>hj ⟨p,inside,gt⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_noncompactifiable_every_sphere_has_unbounded_curvature_or_many_actual_components
