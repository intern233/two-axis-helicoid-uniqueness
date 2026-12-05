import TwoAxisHelicoid.PaperEveryNonemptyStrictSlabBetweenAdjacentSecondarySingularHeightsHasARegularContactWithOneOfItsBoundingFaces
import TwoAxisHelicoid.PaperCappingAStrictlyPositiveMinimalSlabAboveAnInteriorMarkByAWholeAffinePlaneForcesRegularContactOnItsLowerFaceInTheAbsenceOfAnInteriorHeightMinimum
import TwoAxisHelicoid.PaperOneRegularContactOfAnActualOpenSingularSlabWithEitherOfItsFacesForcesThatEntirePuncturedFaceIntoItsClosureAndMakesItsHorizontalProjectionDenseInTheWholePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- In a gap of the singular heights, a nonempty strict slab accumulates
at every regular point of both of its bounding planes. -/
theorem every_nonempty_open_slab_between_adjacent_secondary_singular_heights_accumulates_on_each_entire_punctured_face_independently
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      (∀z∈S,H z∉Ioo (H lo) (H hi)) → K.Nonempty →
      ∀v:E3,v=lo ∨ v=hi → ∀z:E3,H z=H v→z≠v→z∈closure K := by
  intro o b Y Z S H L here lo low hi high K gap ne
  have reg(x:E3)(xk:x∈K):x∉S:=fun xs=>gap x xs xk.2
  have disks:=fun (x:E3)(xk:x∈K)=>every_regular_point_of_the_strict_material_slab_between_two_secondary_singular_levels_has_a_centered_genuine_harmonic_disk_contained_in_that_open_slab
    D nz wh flat normal p tp tz here lo low hi high x xk (reg x xk)
  have plaques:=a_set_filled_by_genuine_centered_original_limit_disks_has_local_physical_minimal_plaques disks
  have inL:closure K⊆L:=closure_minimal (fun _ v=>v.1) (materialSetTrace_closed _ _)
  have nomaxmin(x:E3)(xk:x∈K):
      ¬((∀y∈K,H x≤H y) ∨ (∀y∈K,H y≤H x)):=by
    intro extrem
    obtain ⟨Q,atx,into⟩:=disks x xk
    have in0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
    let F:=fun z=>H (coordinateToEuclidean (Q.position z))
    have at0:F 0=H x:=congrArg H atx
    have ex:IsLocalMin F 0 ∨ IsLocalMax F 0:=by
      rcases extrem with ll|gg
      · left;filter_upwards [ball_mem_nhds (0:ℂ) Q.positive] with z hz
        change F 0≤F z;rw [at0];exact ll _ (into z hz)
      · right;filter_upwards [ball_mem_nhds (0:ℂ) Q.positive] with z hz
        change F z≤F 0;rw [at0];exact gg _ (into z hz)
    have flatx:=Q.a_local_height_extremum_gives_an_actual_planar_germ n in0 ex
    change HasCenteredOriginalFlatGerm s p b D.l n (H (coordinateToEuclidean (Q.position 0))) (coordinateToEuclidean (Q.position 0)) at flatx
    rw [atx] at flatx
    obtain ⟨u,um,eq⟩:=((all_flat_germs_in_a_secondary_first_merger_zoom_with_any_actual_concentration_have_the_common_normal_and_occur_exactly_at_its_true_singular_heights
      D nz wh flat normal p tp tz here ⟨lo,low⟩ x (reg x xk)).1 n flat.1 flatx).2
    change H u=H x at eq
    exact gap u um (by rw [eq];exact xk.2)
  have lc:∃z∈closure K,H z=H lo ∧ z≠lo:=a_minimal_slab_relatively_closed_at_its_interior_heights_and_without_any_global_lower_height_minimum_has_regular_contact_along_its_lower_face
    plaques ne lo n flat.1 (upper:=H hi) (fun _ xm=>xm.2) (fun _ xc h=>⟨inL xc,h⟩) (by rintro ⟨x,xm,bd⟩;exact nomaxmin x xm (Or.inl bd))
  have negative(x:E3):inner ℝ (-n) x= -H x:=inner_neg_left _ _
  have hc:∃z∈closure K,H z=H hi ∧ z≠hi:=by
    obtain ⟨z,zc,eq,neq⟩:=a_minimal_slab_relatively_closed_at_its_interior_heights_and_without_any_global_lower_height_minimum_has_regular_contact_along_its_lower_face
      plaques ne hi (-n) (by simpa using flat.1) (upper:= -H lo)
      (fun x xm=>by change inner ℝ (-n) hi < inner ℝ (-n) x ∧ inner ℝ (-n) x< -H lo;simp only [negative,neg_lt_neg_iff];exact ⟨xm.2.2,xm.2.1⟩)
      (fun x xc bound=>by
        change inner ℝ (-n) hi < inner ℝ (-n) x ∧ inner ℝ (-n) x< -H lo at bound
        simp only [negative,neg_lt_neg_iff] at bound
        exact ⟨inL xc,bound.2,bound.1⟩)
      (by
        rintro ⟨x,xm,bd⟩
        exact nomaxmin x xm (Or.inr (fun y ym=>by have bnd:=bd y ym;change inner ℝ (-n) x ≤ inner ℝ (-n) y at bnd;simpa only [negative,neg_le_neg_iff] using bnd)))
    change inner ℝ (-n) z=inner ℝ (-n) hi at eq
    simp only [negative,neg_inj] at eq
    exact ⟨z,zc,eq,neq⟩
  intro v side
  have hit:∃z:E3,H z=H v ∧ z≠v ∧ z∈closure K:=by
    rcases side with rfl|rfl
    · obtain ⟨z,zc,eq,ne⟩:=lc;exact ⟨z,eq,ne,zc⟩
    · obtain ⟨z,zc,eq,ne⟩:=hc;exact ⟨z,eq,ne,zc⟩
  exact (one_regular_contact_on_either_face_of_a_secondary_singular_slab_forces_contacts_over_its_entire_punctured_face_and_dense_horizontal_projection_of_the_strict_slab
    D nz wh flat normal p tp tz here lo low hi high v side hit).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonempty_open_slab_between_adjacent_secondary_singular_heights_accumulates_on_each_entire_punctured_face_independently
