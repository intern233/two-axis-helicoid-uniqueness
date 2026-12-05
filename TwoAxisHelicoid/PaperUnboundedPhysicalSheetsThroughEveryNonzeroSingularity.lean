import TwoAxisHelicoid.PaperOriginalTotalAreaMaximumPrinciple
import TwoAxisHelicoid.PaperRawDoublePlaneLamination
import TwoAxisHelicoid.PaperClosedPlanarPartOfMarkedSupport
import TwoAxisHelicoid.PaperInfiniteSheetsOnWholeLeaf
import TwoAxisHelicoid.PaperConcentrationEqualsInfiniteSheets
import TwoAxisHelicoid.PaperDoubleSheetsAtConcentration
import TwoAxisHelicoid.PaperRawSingularSetCannotSupportTwoPlaneMaximumPrinciple

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For every genuine raw blowdown, all nonzero curvature singularities lie
on parallel *entire* planes of unbounded true area. At every regular point
of each such plane arbitrarily many original normal sheets occur. The same
closed height set describes every other nonzero concentration point. -/
theorem raw_all_nonzero_singular_points_lie_on_entire_infinite_sheet_planes
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 
    : let C:=areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ)
      ∃n:E3,‖n‖=1 ∧ ∃J:Set ℝ,IsClosed J ∧
        (∀t:ℝ,t∈J ↔ ∀y:E3,inner ℝ n y=t → y∈C) ∧
        (∀x:E3,x≠0 → (x∈C ↔ inner ℝ n x∈J)) ∧
        (∀x∈S,x≠0 → inner ℝ n x∈J) ∧
        (∀x∈L \ S,A.HasUnboundedNormalFiber x ↔ inner ℝ n x∈J) := by
  intro C
  have hm:IsEmbeddedMinimalPuncturedTorus s.image:=⟨s,rfl⟩
  obtain ⟨N,num⟩:=raw_punctured_torus_has_geometric_unit_normal hm
  obtain ⟨nc,un,ort⟩:=original_geometric_normal_in_physical_chart s (M:=s.image) rfl num
  have cl:IsClosed C:=areaConcentrationSet_closed _ _
  have reg {x:E3}(mc:x∈C)(off:x∉S):x∈L \ S:=⟨actual_concentration_point_mem_limit finer outside mc,off⟩
  have dbl {x:E3}(mc:x∈C)(off:x∉S):=
    A.concentration_regular_implies_double_sheets nc un ort finer regular hits (reg mc off) mc
  have same {x:E3}(xr:x∈L \ S):x∈C ↔ A.HasUnboundedNormalFiber x:=
    A.concentration_iff_unbounded_normal_fiber nc un ort finer regular hits outside xr
  have planes:∃n:E3,‖n‖=1 ∧ ∀x∈C,x∉S → ∀y:E3,inner ℝ n y=inner ℝ n x → y∈C:=by
    by_cases ex:∃x∈C,x∉S
    · obtain ⟨p,pm,ps⟩:=ex
      let q:IntrinsicBlowdownLeaf A p:=⟨p,A.mem_leaf_self p⟩
      obtain ⟨n,nn,whole⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set
        nc un ort a shrinks finer A blowup regular hits outside p (reg pm ps) q (dbl pm ps)
      refine ⟨n,nn,?_⟩
      intro x hx off y ht
      have xr:=reg hx off
      let qx:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
      have eq:closure (A.leaf x)={z:E3|inner ℝ n z=inner ℝ n x}:=(whole x xr qx (dbl hx off)).2.1
      have along:=A.unbounded_normal_fiber_everywhere_on_actual_leaf nc un ort finer regular hits outside xr ((same xr).mp hx)
      have sub:A.leaf x⊆C:=fun z hz=>(same (A.leaf_subset_regular xr hz)).mpr (along z hz)
      exact (closure_minimal sub cl) ((Set.ext_iff.mp eq y).mpr ht)
    · refine ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ),by simp,?_⟩
      exact fun x mc off=>False.elim (ex ⟨x,mc,off⟩)
  obtain ⟨n,nn,sat⟩:=planes
  obtain ⟨J,jc,full,decomp⟩:=closed_support_with_planar_regular_points cl n nn sat
  let H:Set E3:={x|inner ℝ n x∈J}
  have hc:IsClosed H:=jc.preimage (innerSL ℝ n).continuous
  have inside:C \ S⊆H:=by
    rintro y ⟨mc,off⟩
    exact ((Set.ext_iff.mp decomp y).mp mc).resolve_right (fun h=>off h.2)
  have dense:=raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin s a shrinks finer A blowup regular hits outside C cl
    (fun _ mc xo=>actual_total_area_concentration_two_plane_maximum_principle s A.positive (shrinks.mono_left finer) mc xo)
  have classify(x:E3)(xn:x≠0):x∈C ↔ inner ℝ n x∈J:=
    ⟨fun h=>(closure_minimal inside hc) (dense x h xn),fun j=>(full _).mp j x rfl⟩
  refine ⟨n,nn,J,jc,full,classify,?_,?_⟩
  · intro x xs xn
    have slow:=raw_nonzero_curvature_blowup_forces_physical_area_concentration s a A.positive shrinks xn (blowup x xs)
    exact (classify x xn).mp (fun U hu=>(slow U hu).mono_left finer)
  · intro x xr
    exact (same xr).symm.trans ⟨fun mc=>inside ⟨mc,xr.2⟩,fun j=>(full _).mp j x rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_all_nonzero_singular_points_lie_on_entire_infinite_sheet_planes
