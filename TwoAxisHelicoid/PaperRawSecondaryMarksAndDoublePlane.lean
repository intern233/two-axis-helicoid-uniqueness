import TwoAxisHelicoid.PaperRawPrescribedPlaneSecondaryMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 800000

/-- At an isolated-origin blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
each selected limiting position determines its own eventual requirements; all are
realized on the very same original indices and at the second scale set by that position. -/
theorem raw_point_dependent_secondary_marks_and_actual_double_planes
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
    ∃n:E3, ‖n‖=1 ∧ (∀y,HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y →
        A.leaf y={z:E3|inner ℝ z n=inner ℝ y n} \ P) ∧
      (∀y:E3,inner ℝ y n=0 → y∉P → HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y) ∧ ∀ x∈L \ P,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ P
      A.leaf x ≠ E →
      ∀ xr : x∈L \ P,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) P, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) P => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v →
                ∀ (Good : ℕ→E3→ℕ→Prop), (∀ i z,∀ᶠ j in (l:Filter ℕ),Good i z j) →
                ∃ t:ℕ→D, ∃ k:ℕ→ℕ, StrictMono k ∧ ∃ q:ℕ→s.carrier,
                  let Z := fun i => (t i).val.val.position
                  let X := fun i => coordinateToEuclidean (s.position (q i))
                  let β := fun i => a (k i)/‖Z i‖
                  (∀ i,Good i (Z i) (k i) ∧ (i:ℝ)+1<‖Z i‖ ∧ inner ℝ (a (k i) • X i) n=c) ∧
                  Tendsto (fun i=>v (t i)) atTop (𝓝 b) ∧ Tendsto (fun i=>‖Z i‖) atTop atTop ∧
                  Tendsto (fun i=>dist (a (k i) • X i) (Z i)) atTop (𝓝 0) ∧
                  (∀i,0<β i) ∧ Tendsto β atTop (𝓝 0) ∧
                  Tendsto (fun i=>dist (β i • X i) ((‖Z i‖)⁻¹ • Z i)) atTop (𝓝 0) ∧
                  Tendsto (fun i=>inner ℝ (β i • X i) n) atTop (𝓝 0) ∧
                  Tendsto (fun i=>(1+‖a (k i) • X i‖)*‖coordinateToEuclidean
                    (surfaceCartesianEquiv (N (X i)) ⨯₃ surfaceCartesianEquiv n)‖) atTop (𝓝 0)) := by
  obtain ⟨n,unit,planes,zero⟩ := raw_no_conformal_fill_forces_parallel_double_planes_at_isolated_origin
    s hs normal hS no finer shrinks A iso regular hits outside
  exact ⟨n,unit,planes,zero,raw_point_dependent_secondary_marks_for_prescribed_parallel_plane_normal
    s hs normal finer shrinks A iso regular hits outside n planes⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_point_dependent_secondary_marks_and_actual_double_planes
