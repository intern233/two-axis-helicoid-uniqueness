import TwoAxisHelicoid.PaperRawOriginalExactHeightFiniteEnds
import TwoAxisHelicoid.PaperPhysicalAnnularDiagonalSelection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 800000

/-- At an isolated-origin blowdown of an arbitrary original surface with
a noncompactifiable end, every nonhorizontal leaf admits a global physical conormal such that
every finite conjugate endpoint yields original equatorial marks on a genuine second
family of scales, retaining arbitrary eventual requirements from the first blowdown. -/
theorem raw_secondary_equatorial_original_marks_from_any_finite_conjugate_end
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
              (∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position)) ∧
              (∀ b∈closure (range v), b∉range v →
                ∀ (good : ℕ→ℕ→Prop), (∀i,∀ᶠ j in (l:Filter ℕ),good i j) →
                ∃ k:ℕ→ℕ, StrictMono k ∧ ∃ q:ℕ→s.carrier, ∃ β:ℕ→ℝ,
                  let X := fun i => coordinateToEuclidean (s.position (q i))
                  (∀i,good i (k i) ∧ inner ℝ (a (k i) • X i) n=c) ∧
                  (∀i,0<β i ∧ ‖β i • X i‖=1) ∧ Tendsto β atTop (𝓝 0) ∧
                  Tendsto (fun i=>‖a (k i) • X i‖) atTop atTop ∧
                  Tendsto (fun i=>inner ℝ (β i • X i) n) atTop (𝓝 0) ∧
                  Tendsto (fun i=>(1+‖a (k i) • X i‖)*‖coordinateToEuclidean
                    (surfaceCartesianEquiv (N (X i)) ⨯₃ surfaceCartesianEquiv n)‖) atTop (𝓝 0)) := by
  obtain ⟨n,unit,all⟩ := raw_finite_conjugate_end_yields_exact_height_small_tilt_on_original s hs normal hS no finer shrinks A iso regular hits outside
  refine ⟨n,unit,?_⟩
  intro x xr E np pr
  let _ := (A.removableLeafChartCore finer regular pr).toTopologicalSpace
  obtain ⟨h,B,count,lines⟩ := all x xr np pr
  refine ⟨h,B,count,?_⟩
  intro c cb p D v
  obtain ⟨ve,cv,t,ends⟩ := lines c cb p
  refine ⟨ve,cv,t,?_⟩
  intro b bc miss good event
  let X := coordinateToEuclidean ∘ s.position
  let tilt := fun q => ‖coordinateToEuclidean (surfaceCartesianEquiv (N (X q)) ⨯₃ surfaceCartesianEquiv n)‖
  apply true_height_tilt_samples_have_secondary_equatorial_scales finer a A.positive shrinks X tilt (fun _ => norm_nonneg _) n c _ good event
  intro R ε ep
  obtain ⟨q,_,_,actual⟩ := ends b bc miss R ε 1 ep zero_lt_one
  filter_upwards [actual 1 zero_lt_one] with j ⟨w,_,eq,far,small⟩
  exact ⟨w,far,eq,small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_secondary_equatorial_original_marks_from_any_finite_conjugate_end
