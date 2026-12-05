import TwoAxisHelicoid.PaperNonfillableEndsHaveGlobalDiskGapLeaves
import TwoAxisHelicoid.PaperRealHeightRangeAndSpatialFrontierFromExtremePlanes
import TwoAxisHelicoid.PaperUpperBoundedGapLeafReachesFullSupremumPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For every blowdown of the prescribed nonfillable original surface the
physical height of every varying leaf fills its entire concentration-free
interval. Its finite spatial boundary is exactly the full boundary planes
of that interval, including all singular points on those planes. -/
theorem raw_nonfillable_surface_gap_leaf_saturates_its_whole_height_component_with_exact_spatial_closure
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
      ∀ (x:E3) (_:x∈L \ S), (∃y∈A.leaf x,inner ℝ n y ≠ inner ℝ n x) →
        let K:=connectedComponentIn Jᶜ (inner ℝ n x)
        (inner ℝ n) '' A.leaf x = K ∧ closure (A.leaf x)=A.leaf x ∪ (inner ℝ n) ⁻¹' frontier K := by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  let W := fun q:s.carrier=> N (coordinateToEuclidean (s.position q))
  have sphereMass:=nonfillable_original_surface_has_physical_concentration_on_every_sphere s hs normal induced noFill A.positive l (shrinks.mono_left finer)
  obtain ⟨n,J,unit,jc,zj,eq,slices,dbl,planes⟩:=raw_concentration_planes_with_countable_slices_and_common_double_normal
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
  have gap(y:E3)(out:inner ℝ n y∉J) : y∉S ∧ y∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) := by
    have nm : y∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) := fun hit=>out ((Set.ext_iff.mp eq y).mp hit)
    refine ⟨?_,nm⟩
    intro sy
    have yn:y≠0:=by rintro rfl;exact out (by simpa only [inner_zero_right] using zj)
    have full:=raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks yn (blowup y sy)
    exact nm (fun V hv=>(full V hv).mono_left finer)
  have emb:=A.single_leaf_position_isEmbedding finer xr (fun z hz=>regular z hz.2) hits W nc un orth single
  apply height_component_and_spatial_boundary_of_extreme_planes (A.leaf_isConnected x).isPreconnected
    (innerSL ℝ n).continuous (A.mem_leaf_self x) jc avoids
  · intro y cy out
    obtain ⟨off,nm⟩:=gap y out
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cy off nm
  · intro B bound
    obtain ⟨t,tj,tb,below,all,_⟩:=raw_upper_bounded_physical_gap_leaf_reaches_its_whole_supremum_plane
      s a shrinks finer A blowup regular hits outside xr unit jc slices gap avoids ⟨v,vx,neq⟩ emb bound
    exact ⟨t,tj,tb,below,all⟩
  · intro B bound
    let K:Set ℝ:={r:ℝ| -r∈J}
    have closedK:IsClosed K:=jc.preimage continuous_neg
    have nk(y:E3):inner ℝ (-n) y∈K ↔ inner ℝ n y∈J:=by change -inner ℝ (-n) y ∈ J ↔ _; rw [inner_neg_left,neg_neg]
    obtain ⟨t,tj,tb,below,all,_⟩:=raw_upper_bounded_physical_gap_leaf_reaches_its_whole_supremum_plane
      s a shrinks finer A blowup regular hits outside (n:=-n) xr (by simpa using unit) closedK
      (by intro r hr; have setEq : {y:E3|inner ℝ (-n) y=r}={y:E3|inner ℝ n y= -r} := by
            ext y;change inner ℝ (-n) y=r ↔ inner ℝ n y= -r;rw [inner_neg_left]; exact neg_eq_iff_eq_neg
          rw [setEq];exact slices (-r) hr)
      (fun y out=>gap y (fun mem=>out ((nk y).mpr mem)))
      (fun y hy mem=>avoids y hy ((nk y).mp mem))
      ⟨v,vx,by simpa only [inner_neg_left,ne_eq,neg_inj] using! neq⟩ emb (B:=-B)
      (by intro y hy;rw [inner_neg_left];exact neg_le_neg (bound y hy))
    refine ⟨-t,tj,by linarith,?_,?_⟩
    · intro y hy
      have le:=below y hy
      rw [inner_neg_left] at le
      change -t < inner ℝ n y
      linarith
    · intro z hz
      apply all
      change inner ℝ (-n) z=t
      rw [inner_neg_left,show inner ℝ n z= -t from hz,neg_neg]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonfillable_surface_gap_leaf_saturates_its_whole_height_component_with_exact_spatial_closure
