import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A continuous compact family in the multiplicity-one region has
continuous copies taking values in the actual surfaces, uniformly
tracking the entire parameter space along the original ultrafilter. -/
theorem raw_single_sheet_compact_parameters_track_uniformly
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {K:Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f:C(K,E3)) (reg:∀ t,f t∈L \ S)
    (regular:∀ t,∃ V∈𝓝 (f t),∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ t,∀ V∈𝓝 (f t),∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ t,¬HasDoubleNormalSheets s N a l S L (f t)) :
    ∃ d:ℕ→C(K,E3),TendstoUniformly (fun j t=>d j t) f (l:Filter ℕ) ∧
      ∀ j t,d j t∈range (fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)) := by
  classical
  obtain ⟨U,π,_,inc,cont,_,uniform⟩:=raw_single_sheet_compact_sets_have_continuous_uniform_lifts finer A
    (isCompact_range f.continuous) (range_nonempty f) (by rintro _ ⟨t,rfl⟩;exact reg t)
    (by rintro _ ⟨t,rfl⟩;exact regular t) (by rintro _ ⟨t,rfl⟩;exact hits t) N nc un orth
    (by rintro _ ⟨t,rfl⟩;exact single t)
  let g:=fun j q=>a j • coordinateToEuclidean (s.position q)
  have cg(j:ℕ):Continuous (g j):=(coordinateToEuclidean.continuous.comp s.smooth.continuous).const_smul (a j)
  let d (j:ℕ):C(K,E3):=if cπ:ContinuousOn (π j) U then
    ⟨fun t=>g j (π j (f t)),(cg j).comp (cπ.comp_continuous f.continuous (fun t=>inc (mem_range_self t)))⟩
    else ContinuousMap.const _ (g j (π j (f (Classical.choice (inferInstance:Nonempty K)))))
  refine ⟨d,?_,?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε ep
    filter_upwards [cont,Metric.tendstoUniformlyOn_iff.mp uniform ε ep] with j cj close t
    simpa only [d,dite_eq_left cj,id_eq,ContinuousMap.coe_mk,g] using close _ (mem_range_self t)
  · intro j t
    dsimp only [d]
    split <;> exact mem_range_self _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_single_sheet_compact_parameters_track_uniformly
