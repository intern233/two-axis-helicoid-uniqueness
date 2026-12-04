import TwoAxisHelicoid.PaperNoncompactifiableIsolatedBlowdownPlanes
import TwoAxisHelicoid.PaperConcentrationEqualsInfiniteSheets
import TwoAxisHelicoid.PaperClosedParallelConcentrationPlanes
import TwoAxisHelicoid.PaperDoubleSheetsAtConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
/-- In the isolated-singularity alternative a failure to fill the original conformal
end forces the physical area concentration set of every true blow-down to be exactly
a closed union of complete parallel planes. Each of its regular points has unbounded
original sheet multiplicity along the same scales. -/
theorem raw_no_conformal_fill_forces_complete_parallel_concentration_planes
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
        ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
            IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,∃T:Set ℝ,‖n‖=1 ∧ IsClosed T ∧ 0∈T ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ y n∈T} ∧
      (∀y:E3,y∉P→(inner ℝ y n∈T ↔ A.HasUnboundedNormalFiber y)) ∧
      (∀y:E3,inner ℝ y n∈T→y∉P→A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ P):=by
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨n,un,planes,_⟩:=raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin s hs normal hS no finer shrinks A iso regular hits outside
  let C:=areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)
  have sphere(r:ℝ)(rp:0<r):∃z∈C,‖z‖=r:=by
    obtain ⟨z,eq,cz⟩:=raw_area_concentration_on_every_sphere_of_no_conformal_fill s hs normal hS no A.positive l (shrinks.mono_left finer) r rp
    exact ⟨z,cz,eq⟩
  have live(w:E3)(cw:w∈C):w∈L:=actual_concentration_point_mem_limit finer outside cw
  have equiv(w:E3)(hw:w∈L \ P):w∈C ↔ A.HasUnboundedNormalFiber w:=
    A.concentration_iff_unbounded_normal_fiber nc unit orth finer regular hits outside hw
  have whole(w:E3)(cw:w∈C)(out:w∉P):A.leaf w={z:E3|inner ℝ z n=inner ℝ w n} \ P:=
    planes w (A.concentration_regular_implies_double_sheets nc unit orth finer regular hits ⟨live w cw,out⟩ cw)
  have sat(w:E3)(cw:w∈C)(wn:w≠0)(y:E3)(slice:inner ℝ y n=inner ℝ w n)(yn:y≠0):y∈C:=by
    have out:w∉P:=fun h=>wn (iso h)
    have wr:w∈L \ P:=⟨live w cw,out⟩
    have yr:y∈A.leaf w:=by rw [whole w cw out];exact ⟨slice,fun h=>yn (iso h)⟩
    have my:=A.unbounded_normal_fiber_everywhere_on_actual_leaf nc unit orth finer regular hits outside wr ((equiv w wr).mp cw) y yr
    exact (equiv y my.choose).mpr my
  obtain ⟨T,cl,zt,c,_⟩:=closed_set_of_parallel_punctured_planes C (areaConcentrationSet_closed _ _) n un sphere sat
  refine ⟨n,T,un,cl,zt,c,?_,?_⟩
  · intro y out
    constructor
    · intro h
      have yc:y∈C:=c.symm ▸ h
      exact (equiv y ⟨live y yc,out⟩).mp yc
    · intro my
      have yc: y∈C:=(equiv y my.choose).mpr my
      rwa [c] at yc
  · intro y ht out
    exact whole y (c.symm ▸ ht) out
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_forces_complete_parallel_concentration_planes
