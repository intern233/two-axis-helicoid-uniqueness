import TwoAxisHelicoid.PaperAnyRegularTwoAxisBlowdownPatchThroughTheCommonPerpendicularHasAHalfTurnInvariantSurfaceGerm
import TwoAxisHelicoid.PaperAnInvariantRegularSurfaceGermTangentToTheCommonPerpendicularContainsItsActualStraightInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- Every nonzero third-axis point in the raw limit belongs together
with a relative open interval of the same straight line to one actual
regular leaf. -/
theorem a_regular_original_blowdown_leaf_at_a_nonzero_third_axis_point_contains_its_full_straight_interval
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {t:ℝ}(tn:t≠0)(good:coordinateToEuclidean ![0,t,0]∈L \ S):
    ∀ᶠ u in 𝓝 t,coordinateToEuclidean ![0,u,0]∈A.leaf (coordinateToEuclidean ![0,t,0]):=by
  let x:=coordinateToEuclidean ![0,t,0]
  let P:=A.patches x good
  have z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have tan:=two_axis_blowdown_regular_transverse_misses_x2Axis s horizontal vertical sh finer A tn good
  have eq:=A.tangentPlane_eq_of_patch good P z0 P.center
  rw [←eq] at tan
  obtain ⟨r,rp,_,_,inL⟩:=A.leaf_contains_patch_nbhd good (A.mem_leaf_self x) P
  have germ:=a_halfturn_invariant_regular_surface_germ_tangent_to_its_axis_contains_the_actual_line_germ
    (surfaceCartesianEquiv.symm.injective P.center) (P.analytic 0 z0).contDiffAt (P.regular 0 z0) tan
    (every_actual_regular_patch_centered_on_the_common_perpendicular_is_invariant_as_a_germ s horizontal vertical A.positive P)
  filter_upwards [germ (ball 0 r) (ball_mem_nhds _ rp)] with u hu
  obtain ⟨w,wr,eq⟩:=hu
  rw [←eq]
  exact (inL w wr).1

/-- On either open ray, one genuine material limit point forces all
other points of that same ray into the same regular leaf of the
original blowdown. The singularities elsewhere may be arbitrary. -/
theorem every_entire_connected_interval_of_the_third_axis_away_from_zero_belongs_to_the_single_leaf_of_any_material_point_on_it
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    {J:Set ℝ}(conn:IsPreconnected J)(no:0∉J){t:ℝ}(jt:t∈J)(hit:coordinateToEuclidean ![0,t,0]∈L):
    ∀u∈J,coordinateToEuclidean ![0,u,0]∈A.leaf (coordinateToEuclidean ![0,t,0]):=by
  let axis:=fun w:ℝ=>coordinateToEuclidean ![0,w,0]
  have ca:Continuous axis:=coordinateToEuclidean.continuous.comp (continuous_pi (fun k=>by fin_cases k <;> first | exact continuous_const | exact continuous_id))
  let T: Set J:={u|axis u∈A.leaf (axis t)}
  have good(u:ℝ)(uj:u∈J):axis u∉S:=
    paper_blowdown_third_axis_regular s horizontal vertical A.positive sh blow u (fun eq=>no (eq ▸ uj))
  have loc(u:J):∀ᶠ v in 𝓝 u,v∈T ↔ u∈T:=by
    by_cases present:axis u∈L
    · have near:=a_regular_original_blowdown_leaf_at_a_nonzero_third_axis_point_contains_its_full_straight_interval
          s horizontal vertical sh finer A (fun eq=>(no (eq ▸ u.2))) ⟨present,good u u.2⟩
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually near] with v vis
      change axis v∈A.leaf (axis t) ↔ axis u∈A.leaf (axis t)
      rcases A.leaf_eq_or_disjoint (axis t) (axis u) with eq|ds
      · rw [eq];exact iff_of_true vis (A.mem_leaf_self _)
      · exact iff_of_false (fun h=>disjoint_left.mp ds h vis) (fun h=>disjoint_left.mp ds h (A.mem_leaf_self _))
    · have miss:∀ᶠ v:J in 𝓝 u,axis v∉L:=(ca.comp continuous_subtype_val).continuousAt.tendsto.eventually (A.closedL.isOpen_compl.mem_nhds present)
      have only:A.leaf (axis t)⊆L:=fun _ h=>(A.leaf_subset_regular ⟨hit,good t jt⟩ h).1
      exact miss.mono (fun _ mv=>iff_of_false (fun h=>mv (only h)) (fun h=>present (only h)))
  have op:IsOpen T:=isOpen_iff_mem_nhds.mpr fun u hu=>(loc u).mono (fun _ eq=>eq.mpr hu)
  have co:IsOpen Tᶜ:=isOpen_iff_mem_nhds.mpr fun u hu=>(loc u).mono (fun _ eq hv=>hu (eq.mp hv))
  let _ : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp conn
  have full:T=univ:=IsClopen.eq_univ ⟨isOpen_compl_iff.mp co,op⟩ ⟨⟨t,jt⟩,A.mem_leaf_self _⟩
  intro u ju
  exact show (⟨u,ju⟩:J)∈T from full ▸ mem_univ _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_regular_original_blowdown_leaf_at_a_nonzero_third_axis_point_contains_its_full_straight_interval
#print axioms TwoAxisHelicoid.Paper.every_entire_connected_interval_of_the_third_axis_away_from_zero_belongs_to_the_single_leaf_of_any_material_point_on_it
