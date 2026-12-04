import TwoAxisHelicoid.PaperInfiniteFiberForcesAreaConcentration
import TwoAxisHelicoid.PaperActualInfiniteNormalFiber
import TwoAxisHelicoid.PaperInfiniteSheetsOnWholeLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory Function Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal RealInnerProductSpace
theorem BlowdownRegularAtlas.concentration_iff_unbounded_normal_fiber
    {s:PaperSurface} {N:s.carrier→E3} (nc:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (hx:x∈L \ P):
    x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) ↔ A.HasUnboundedNormalFiber x:=by
  let n:=euclideanUnitChartNormal (A.patches x hx).position 0
  have angle:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside N unit orth (by norm_num:(0:ℝ)<1/4)
  have un:‖n‖=1:=euclideanUnitChartNormal_unit ((A.patches x hx).regular 0 (mem_ball_self (by norm_num)))
  obtain ⟨V,near,B,rb⟩:=regular x hx.2
  constructor
  · intro mass
    exact ⟨hx,raw_regular_concentration_gives_infinite_normal_fiber s A.positive mass ⟨V,near,B,finer rb⟩ N nc unit orth n un angle⟩
  · rintro ⟨_,many⟩
    exact raw_infinite_normal_fiber_gives_regular_area_concentration s A.positive ⟨V,near,B,finer rb⟩ N nc unit orth n un angle many

theorem actual_concentration_point_mem_limit {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {L:Set E3} (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {x:E3} (conc:x∈areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)):x∈L:=by
  by_contra h
  obtain ⟨V,near,miss⟩:=outside x h
  have mass:=conc V near
  have pos:=mass.eventually (Ioi_mem_nhds (by simp : (0:ℝ≥0∞)<⊤))
  have missing:∀ᶠ j in (l:Filter ℕ),∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V:=finer miss
  obtain ⟨j,m,gt⟩:=(missing.and pos).exists
  have e:((fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)) ⁻¹' V)=∅:=eq_empty_iff_forall_notMem.mpr m
  change 0<(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea _ at gt
  rw [e,measure_empty,mul_zero] at gt
  exact (lt_irrefl _ gt)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.concentration_iff_unbounded_normal_fiber
#print axioms TwoAxisHelicoid.Paper.actual_concentration_point_mem_limit
