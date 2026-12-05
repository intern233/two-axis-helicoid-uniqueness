import TwoAxisHelicoid.PaperClosedSubsetOfLipschitzCurveHasTraceContact
import TwoAxisHelicoid.PaperLipschitzSecantGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Near every nonzero point a closed set obeying the two-plane maximum
principle has regular points arbitrarily close. It cannot have any open
part supported only on the singular curves of a raw blowdown. -/
theorem raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 
    (Z:Set E3) (closed:IsClosed Z)
    (noTest:∀ z∈Z,z≠0 → ¬HasStrictTwoPlaneMaximum Z z) :
    ∀ z∈Z,z≠0 → z∈closure (Z \ S) := by
  intro z zz nz
  by_cases notS:z∉S
  · exact subset_closure ⟨zz,notS⟩
  have sz:z∈S:=not_not.mp notS
  by_contra absent
  have openN : z ∈ (closure (Z \ S))ᶜ ∩ ({0}:Set E3)ᶜ := ⟨absent,nz⟩
  obtain ⟨η,ep,near⟩:=Metric.mem_nhds_iff.mp ((isClosed_closure.isOpen_compl.inter
    isClosed_singleton.isOpen_compl).mem_nhds openN)
  obtain ⟨f,ρ,C,rp,cp,fn,inj,cone⟩:=raw_singular_set_single_local_lipschitz_projection
    s a shrinks finer A blowup regular hits outside sz nz
  obtain ⟨γ,K,lip,inv,agrees,_⟩:=entire_lipschitz_graph_of_single_projection
    (show (S∩ball z ρ).Nonempty from ⟨z,sz,mem_ball_self rp⟩) f fn cp inj cone
  let d:=min η ρ
  have dp:0<d:=lt_min ep rp
  have gr (y:E3) (hy:y∈Z∩ball z d) : γ (f y)=y := by
    have close:=near (ball_subset_ball (min_le_left η ρ) hy.2)
    have yS:y∈S:=by
      by_contra out
      exact close.1 (subset_closure ⟨hy.1,out⟩)
    exact agrees y ⟨yS,ball_subset_ball (min_le_right η ρ) hy.2⟩
  obtain ⟨p,hp,test⟩:=closed_subset_of_lipschitz_height_graph_has_two_plane_maximum
    closed zz dp f γ lip inv gr
  exact noTest p hp.1 (near (ball_subset_ball (min_le_left η ρ) hp.2)).2 test

/-- If the same set meets every physical sphere about zero, its regular
part is dense also at the origin. -/
theorem closed_set_is_closure_of_regular_part_of_all_spheres
    {Z S:Set E3} (cl:IsClosed Z)
    (off:∀ z∈Z,z≠0 → z∈closure (Z \ S)) (spheres:∀r:ℝ,0<r→∃z∈Z,‖z‖=r) :
    closure (Z \ S)=Z := by
  refine Subset.antisymm (closure_minimal sdiff_subset cl) ?_
  intro z zZ
  by_cases nz:z=0
  · subst z
    rw [Metric.mem_closure_iff]
    intro e ep
    obtain ⟨w,wz,wn⟩:=spheres (e/2) (half_pos ep)
    have wp:0<‖w‖:=wn ▸ half_pos ep
    obtain ⟨v,vs,near⟩:=Metric.mem_closure_iff.mp (off w wz (norm_pos_iff.mp wp)) (e/2) (half_pos ep)
    refine ⟨v,vs,?_⟩
    have d:=dist_triangle 0 w v
    rw [dist_zero_left w,wn] at d
    linarith
  · exact off z zZ nz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin
#print axioms TwoAxisHelicoid.Paper.closed_set_is_closure_of_regular_part_of_all_spheres
