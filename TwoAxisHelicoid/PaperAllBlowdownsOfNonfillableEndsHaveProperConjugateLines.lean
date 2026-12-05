import TwoAxisHelicoid.PaperNonfillableOriginalEndHasAreaOnEverySphere
import TwoAxisHelicoid.PaperPhysicalConcentrationPlanesHaveCountableSlices
import TwoAxisHelicoid.PaperEveryRegularSingleLeafSliceIsAProperLineOffSingularHeights
import TwoAxisHelicoid.PaperRawRemovableDoubleLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For any raw blowdown of a genuinely nonfillable original end,
all but countably many heights on each nonhorizontal leaf have only
proper embedded lines with true conjugate coordinate. -/
theorem raw_nonfillable_ends_have_proper_conjugate_lines_on_every_nonhorizontal_leaf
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
    ∃n:E3, ‖n‖=1 ∧ ∀ x∈L \ S,
      let E := {w:E3 | inner ℝ w n = inner ℝ x n} \ S
      A.leaf x ≠ E →
      ∀ xr : x∈L \ S,
        letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
        ∃ h : FilledLeafExactConormal (A.leaf x) S, ∃ B : Set ℝ, B.Countable ∧
          ∀ c∉B, ∀ p : (fun q : RemovableLeafPoint (A.leaf x) S => inner ℝ q.position n) ⁻¹' {c},
            let D := connectedComponent p
            let v := fun q : D => surfaceCartesianEquiv n ⬝ᵥ h.primitive q.val.val
            IsOpenEmbedding v ∧ Convex ℝ (range v) ∧
              ∃ e : ℝ ≃ₜ D, IsClosedEmbedding (fun t => (e t).val.val.position) ∧ IsProperMap (fun t => (e t).val.val.position) := by
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let W:=fun q:s.carrier=>N (coordinateToEuclidean (s.position q))
  have spheres:=nonfillable_original_surface_has_physical_concentration_on_every_sphere s hs normal induced noFill A.positive l (shrinks.mono_left finer)
  obtain ⟨n,J,unit,jc,zj,area,_,dbl,whole⟩:=raw_concentration_planes_with_countable_slices_and_common_double_normal s a shrinks finer A
    blowup regular hits outside nc nu orth spheres
  have singHeight(y:E3)(sy:y∈S) : inner ℝ n y∈J := by
    by_cases yz:y=0
    · simpa only [yz,inner_zero_right] using zj
    have full:=raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks yz (blowup y sy)
    exact (Set.ext_iff.mp area y).mp (fun V hv=>(full V hv).mono_left finer)
  have planes (y:E3) (dy:HasDoubleNormalSheets s W a l S L y) : A.leaf y = {z:E3|inner ℝ z n=inner ℝ y n} \ S := by
    simpa only [real_inner_comm _ n] using dbl y dy.1 dy
  refine ⟨n,unit,?_⟩
  intro x xr E notplane proof
  have diff (y:E3) (yl:y∈A.leaf x) : A.leaf y ≠ {w:E3 | inner ℝ w n=inner ℝ y n} \ S := by
    intro py
    have same:=(A.leaf_eq_or_disjoint x y).resolve_right (fun dis=>disjoint_left.mp dis yl (A.mem_leaf_self y))
    have pl:=same.trans py
    have height:inner ℝ x n=inner ℝ y n:=((Set.ext_iff.mp pl x).mp (A.mem_leaf_self x)).1
    exact notplane (by simpa only [E,height] using pl)
  have single (y:E3) (yl:y∈A.leaf x) : ¬HasDoubleNormalSheets s W a l S L y:=fun d=>diff y yl (planes y d)
  have miss (y:E3) (yl:y∈A.leaf x) : inner ℝ n y ∉ J := by
    intro j
    apply diff y yl
    simpa only [real_inner_comm _ n] using whole y j (A.leaf_subset_regular xr yl).2
  obtain ⟨h,B,cnt,lines⟩:=A.single_filled_generic_physical_slices_away_from_singular_heights_are_proper_lines finer regular hits outside proof
    W nc nu orth single shrinks n planes
  refine ⟨h,insert 0 B,cnt.insert _,?_⟩
  intro c outsideB p
  have nz : c≠0:=fun e=>outsideB (e.symm ▸ mem_insert _ _)
  have cb : c∉B:=fun mem=>outsideB (mem_insert_of_mem _ mem)
  have hp : inner ℝ p.val.position n=c:=p.property
  have position : p.val.position≠0:=by intro z;rw [z,inner_zero_left] at hp;exact nz hp.symm
  have onLeaf : p.val.position∈A.leaf x:=by
    rcases p.val.lies with ok|⟨sp,model⟩
    · exact ok
    · exact False.elim (single x (A.mem_leaf_self x) (raw_removable_leaf_double_throughout s nc nu orth a shrinks finer A
        blowup regular hits outside sp position xr model x (A.mem_leaf_self x)))
  apply lines c cb _ p
  intro y sy h
  have equal : inner ℝ n y = inner ℝ n p.val.position := (real_inner_comm _ _).trans ((h.trans hp.symm).trans (real_inner_comm _ _))
  exact miss _ onLeaf (equal ▸ singHeight y sy)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_ends_have_proper_conjugate_lines_on_every_nonhorizontal_leaf
