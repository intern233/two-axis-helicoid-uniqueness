import TwoAxisHelicoid.PaperNonfillableOriginalEndHasAreaOnEverySphere
import TwoAxisHelicoid.PaperPhysicalConcentrationPlanesHaveCountableSlices
import TwoAxisHelicoid.PaperVariableHeightLeafHasGlobalHarmonicDisk
import TwoAxisHelicoid.PaperSingleLeavesAreSimplyConnectedInArbitraryAreaGaps
import TwoAxisHelicoid.PaperTrueSingleLeafSlicesEscapingArbitrarySingularHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For a genuinely nonfillable original punctured torus, every blowdown
leaf with varying height has a global harmonic conformal disk parameter
and each of its horizontal level components reaches every larger sphere.
There is no axis, prescribed singular set or external regularity input. -/
theorem raw_nonfillable_surface_has_global_disk_parameters_and_unbounded_gap_slices
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {M : Set E3} (hs : s.image = M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {T : ChartedSpace ℂ M} (induced : IsComplexStructureOf M N T)
    (noFill : letI := T
      ¬∃ U : ChartedSpace ℂ (OnePoint M), letI := U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) :
    ∃ (n:E3) (J:Set ℝ), ‖n‖=1 ∧ IsClosed J ∧ 0∈J ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)={y:E3|inner ℝ n y∈J} ∧
      ∀ (x:E3) (xr:x∈L \ S), (∃y∈A.leaf x,inner ℝ n y ≠ inner ℝ n x) →
        (∀ z∈A.leaf x,inner ℝ n z∉J) ∧
        (letI := A.intrinsicLeafTopology xr
         ∃ (h:RiemannUnitDisk ≃ₜ IntrinsicBlowdownLeaf A x) (Z:ℂ→E3),
           (∀ w,(h w).position=Z (w:ℂ)) ∧ ∀z∈ball (0:ℂ) 1,HarmonicAt Z z ∧
             (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
        (letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
         ∀p:RemovableLeafPoint (A.leaf x) S,p.position∈A.leaf x →
           let K := connectedComponentIn {q:RemovableLeafPoint (A.leaf x) S|inner ℝ q.position n=inner ℝ p.position n} p
           ∀R:ℝ, ‖p.position‖≤R → ∃q∈K, ‖RemovableLeafPoint.position q‖=R) := by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let W := fun q:s.carrier=> N (coordinateToEuclidean (s.position q))
  have sphereMass:=nonfillable_original_surface_has_physical_concentration_on_every_sphere s hs normal induced noFill A.positive l (shrinks.mono_left finer)
  obtain ⟨n,J,unit,jc,zj,eq,_,dbl,planes⟩:=raw_concentration_planes_with_countable_slices_and_common_double_normal
    s a shrinks finer A blowup regular hits outside nc un orth sphereMass
  refine ⟨n,J,unit,jc,zj,eq,?_⟩
  intro x xr vary
  obtain ⟨v,vx,neq⟩:=vary
  have different(y:E3)(hy:y∈A.leaf x) : A.leaf y ≠ {z:E3|inner ℝ n z=inner ℝ n y} \ S := by
    intro flat
    have same:=(A.leaf_eq_or_disjoint x y).resolve_right (fun dis=>disjoint_left.mp dis hy (A.mem_leaf_self y))
    have ident:=same.trans flat
    exact neq (((Set.ext_iff.mp ident v).mp vx).1.trans (((Set.ext_iff.mp ident x).mp (A.mem_leaf_self x)).1.symm))
  have avoids(y:E3)(hy:y∈A.leaf x) : inner ℝ n y∉J:=fun j=>different y hy (planes y j (A.leaf_subset_regular xr hy).2)
  have single(y:E3)(hy:y∈A.leaf x) : ¬ HasDoubleNormalSheets s W a l S L y:=fun d=>different y hy (dbl y (A.leaf_subset_regular xr hy) d)
  have sc:=A.single_leaf_in_a_physical_height_gap_is_intrinsically_simply_connected finer xr regular hits outside W nc un orth
    single A.positive shrinks n unit jc zj eq blowup avoids
  refine ⟨avoids,?_,?_⟩
  · have sign:=continuous_connected_set_avoiding_height_lies_on_one_side (t:=(0:ℝ)) (f:=fun y:E3=>inner ℝ n y) (A.leaf_isConnected x).isPreconnected
        (innerSL ℝ n).continuous (A.mem_leaf_self x) (fun y hy e=>avoids y hy (e.symm ▸ zj))
    rcases sign with above|below
    · exact A.positive_varying_height_leaf_has_global_conformal_disk xr above ⟨v,vx,neq⟩ sc
    · apply A.positive_varying_height_leaf_has_global_conformal_disk (n:=-n) xr _ _ sc
      · intro y hy; rw [inner_neg_left];exact neg_pos.mpr (below y hy)
      · refine ⟨v,vx,?_⟩; rw [inner_neg_left,inner_neg_left,ne_eq,neg_inj];exact neq
  · intro p pl
    have doublePlanes (y:E3) (dy:HasDoubleNormalSheets s W a l S L y) :
        A.leaf y={w:E3|inner ℝ w n=inner ℝ y n} \ S:=by simpa only [real_inner_comm _ n] using dbl y dy.1 dy
    apply A.single_filled_slice_missing_singularities_reaches_every_exterior_sphere finer regular hits outside xr
      W nc un orth single shrinks n doublePlanes p
    intro y ys ht
    have yl : inner ℝ n y∈J := by
      by_cases zero:y=0
      · simpa only [zero,inner_zero_right] using zj
      have full:=raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks zero (blowup y ys)
      exact (Set.ext_iff.mp eq y).mp (fun V hV=>(full V hV).mono_left finer)
    have same : inner ℝ n y = inner ℝ n p.position := by simpa only [real_inner_comm _ n] using ht
    exact avoids p.position pl (same ▸ yl)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_surface_has_global_disk_parameters_and_unbounded_gap_slices
