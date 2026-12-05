import TwoAxisHelicoid.PaperGenuineAxialCentralPlanesSeparateEveryMaterialConcentrationAndEveryDoubleLeafIntoTheirActualSingularLevels
import TwoAxisHelicoid.PaperTrueSingleBlowdownLeavesRelativelyClosedInsideASlabOfAllowedHeightsAreSimplyConnected
import TwoAxisHelicoid.PaperNonfillableEndsHaveGlobalDiskGapLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Variable leaves in actual two-axis blowdowns with a central axial
flat plane have global conformal disk coordinates. Each genuine section
component reaches every exterior sphere. -/
theorem true_axial_central_planes_admit_actual_global_harmonic_disk_parameters_and_unbounded_slices_on_every_gap_leaf
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
     {n:E3}(axis:n=e1 ∨ n=e3)(flat:IsFlatBlowdownPlane A n 0):
    let J:Set ℝ:={t|t • n∈S}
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
  intro J
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let W:=fun p:s.carrier=>N (coordinateToEuclidean (s.position p))
  obtain ⟨jc,zj,singular,eq,_,dbl,planes⟩:=true_central_axis_separates_physical_mass_and_double_sheets_into_its_genuine_singular_height_levels s normal hT horizontal vertical finer shrinks A blowup regular hits outside axis flat
  have unit:=flat.1
  intro x xr vary
  obtain ⟨v,vx,neq⟩:=vary
  have different(y:E3)(hy:y∈A.leaf x) : A.leaf y ≠ {z:E3|inner ℝ n z=inner ℝ n y} \ S := by
    intro flat
    have same:=(A.leaf_eq_or_disjoint x y).resolve_right (fun dis=>disjoint_left.mp dis hy (A.mem_leaf_self y))
    have ident:=same.trans flat
    exact neq (((Set.ext_iff.mp ident v).mp vx).1.trans (((Set.ext_iff.mp ident x).mp (A.mem_leaf_self x)).1.symm))
  have avoids(y:E3)(hy:y∈A.leaf x) : inner ℝ n y∉J:=fun j=>different y hy (planes y j (A.leaf_subset_regular xr hy).2)
  have single(y:E3)(hy:y∈A.leaf x) : ¬ HasDoubleNormalSheets s W a l S L y:=fun d=>different y hy (dbl y (A.leaf_subset_regular xr hy) d)
  have sc:=A.single_leaf_relatively_closed_at_all_its_allowed_heights_is_intrinsically_simply_connected finer xr regular hits outside W nc un orth
    single A.positive shrinks n unit jc zj (by
      intro y yc hy
      exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr yc (fun ys=>hy (singular y ys)) (fun mass=>hy (eq mass))) avoids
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
    have same : inner ℝ n y = inner ℝ n p.position := by simpa only [real_inner_comm _ n] using ht
    exact avoids p.position pl (same ▸ singular y ys)


end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axial_central_planes_admit_actual_global_harmonic_disk_parameters_and_unbounded_slices_on_every_gap_leaf
