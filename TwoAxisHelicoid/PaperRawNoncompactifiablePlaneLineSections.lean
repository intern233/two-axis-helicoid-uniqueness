import TwoAxisHelicoid.PaperPhysicalRegularSlicesAreProperLines
import TwoAxisHelicoid.PaperNoncompactifiableIsolatedBlowdownPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At an isolated-origin blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
all but countably many horizontal heights have only proper embedded real
lines as their components, with true conjugate coordinate on each. -/
theorem raw_no_conformal_fill_forces_proper_line_sections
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
    ∃n:E3, ‖n‖=1 ∧ ∀ x∈L \ P,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ P
      A.leaf x ≠ E →
      ∀ xr : x∈L \ P,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) P, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              ∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position) := by
  obtain ⟨n,un,planes,_⟩ := raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin
    s hs normal hS no finer shrinks A iso regular hits outside
  obtain ⟨nc,unit,orth⟩ := original_geometric_normal_in_physical_chart s hs normal
  let V := N ∘ coordinateToEuclidean ∘ s.position
  refine ⟨n,un,?_⟩
  intro x xr E notplane
  have single (y : E3) (yl : y∈A.leaf x) : ¬ HasDoubleNormalSheets s V a l P L y := by
    intro doub
    have eq := (A.leaf_eq_or_disjoint x y).resolve_right (fun dis => disjoint_left.mp dis yl (A.mem_leaf_self y))
    have pl := eq.trans (planes y doub)
    have hx : x∈{w:E3 | inner ℝ w n = inner ℝ y n} \ P := pl ▸ A.mem_leaf_self x
    apply notplane
    have same : inner ℝ x n = inner ℝ y n := hx.1
    simpa only [E,same] using pl
  intro proof
  exact A.single_filled_generic_physical_slices_are_proper_lines finer regular hits outside proof
    V nc unit orth single shrinks n (fun y hy => by rw [show y=0 from iso hy,inner_zero_left]) planes
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_forces_proper_line_sections
