import TwoAxisHelicoid.PaperInAnyUnmarkedBlowdownASingleRegularPositiveFlatFaceForcesEveryBoundedCoreComponentBelowEveryPositiveHeight
import TwoAxisHelicoid.PaperTheActualDistinguishedCoreBallOfEveryUnmarkedBlowdownReachesOffItsCentralPlaneUnlessTheEquatorialAnnulusContainsASingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The opposite side of a regular positive plane is distinguished by the
actual core component. Its ball of radius four reaches a strictly negative
limiting height. Every genuine negative flat level contains a singularity. -/
theorem one_regular_positive_plane_forces_a_negative_limit_of_the_actual_radius_four_core_component_and_true_singularities_on_every_negative_flat_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}{c:ℝ}(cp:0<c)(face:IsFlatBlowdownPlane A m c)
    (plane:∀v:E3,inner ℝ v m=c→v∉S):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    (∃x∈L,‖x‖≤4 ∧ inner ℝ x m<0 ∧ ∃p:ℕ→s.carrier,
      (∀ᶠ i in (l:Filter ℕ),p i∈connectedComponentIn ((Y i) ⁻¹' ball 0 4) core) ∧
      Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 x)) ∧
    ∀d:ℝ,d<0→IsFlatBlowdownPlane A m d→∃w∈S,inner ℝ w m=d:=by
  intro X Y
  obtain ⟨n,f0,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  have central:IsFlatBlowdownPlane A m 0:=by
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off face f0 with eq|eq
    · rw [eq];exact f0
    · rw [eq];simpa only [neg_zero] using flat_plane_neg_normal A f0
  have neg:=(a_single_regular_positive_flat_plane_forces_every_nonnegative_material_height_to_be_genuinely_flat_and_all_noncore_singularities_strictly_negative s fine sh A blow reg hits off core cp face plane).1
  obtain ⟨x,xl,small,p,member,cv,alt⟩:=the_distinguished_core_component_of_every_original_blowdown_has_an_off_plane_limit_or_an_equatorial_singularity s core fine sh A reg hits off central
  have noPositive(k:E3){v:ℝ}(vp:0<v)(fl:IsFlatBlowdownPlane A k v)(regface:∀y:E3,inner ℝ y k=v→y∉S):inner ℝ x k≤0:=by
    by_contra! pos
    have eps:=half_pos pos
    have bounds:=a_single_positive_regular_flat_face_pins_each_actual_bounded_core_component_below_every_positive_height_in_an_arbitrary_unmarked_blowdown s fine sh A blow reg hits off core vp fl regface 4 _ eps
    have hc:Tendsto (fun i=>inner ℝ (Y i (p i)) k) (l:Filter ℕ) (𝓝 (inner ℝ x k)):=cv.inner (tendsto_const_nhds (x:=k))
    have high:∀ᶠ i in (l:Filter ℕ),inner ℝ x k/2< inner ℝ (Y i (p i)) k:=hc.eventually (Ioi_mem_nhds (half_lt_self pos))
    obtain ⟨i,large,mem,bd⟩:=(high.and (member.and bounds)).exists
    exact large.not_ge (bd _ mem).le
  have strict:inner ℝ x m<0:=by
    rcases alt with ne|⟨xs,lb,_⟩
    · exact lt_of_le_of_ne (noPositive m cp face plane) ne
    · apply neg x xs
      intro eq
      rw [eq,norm_zero] at lb
      norm_num at lb
  refine ⟨⟨x,xl,small,strict,p,member,cv⟩,?_⟩
  intro d dn fd
  by_contra missing
  have nn(y:E3)(e:inner ℝ y (-m)= -d):y∉S:=by
    rw [inner_neg_right,neg_inj] at e
    exact fun ys=>missing ⟨y,ys,e⟩
  have protect:=noPositive (-m) (neg_pos.mpr dn) (flat_plane_neg_normal A fd) nn
  rw [inner_neg_right] at protect
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_regular_positive_plane_forces_a_negative_limit_of_the_actual_radius_four_core_component_and_true_singularities_on_every_negative_flat_plane
