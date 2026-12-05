import TwoAxisHelicoid.PaperCountablyManyRawSingularitiesLeaveRegularTangentPetalsEnclosingEachUpperHalfplaneSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology Matrix ComplexConjugate

/-- A zero-height point of the physical plane of the two lines. -/
def trueTwoAxisPlanePoint (z:ℂ):E3:=coordinateToEuclidean ![z.re,0,z.im]

theorem physical_projection_from_the_zero_height_plane (z:ℂ):
    physicalTwoAxisAmbientProjection (trueTwoAxisPlanePoint z)=z:=by apply Complex.ext <;> rfl

theorem physical_norm_on_the_zero_height_plane (z:ℂ):‖trueTwoAxisPlanePoint z‖=‖z‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  change ‖z.re‖^2+‖(0:ℝ)‖^2+‖z.im‖^2=_
  simp [Real.norm_eq_abs,pow_two]

/-- Any nonzero central-plane point lies in the upper half-plane in
one of the four quarter-turn frames of the two actual lines. -/
theorem some_signed_quarter_turn_makes_a_nonzero_central_plane_point_strictly_upper
    (o:E3)(oh:o 1=0)(nz:o≠0):
    ∃k:ℂ,(k=1 ∨ k= -1 ∨ k=Complex.I ∨ k= -Complex.I) ∧
      ‖k‖=1 ∧ 0<(k*physicalTwoAxisAmbientProjection o).im:=by
  have qr:(physicalTwoAxisAmbientProjection o).re=o 0:=rfl
  have qi:(physicalTwoAxisAmbientProjection o).im=o 2:=rfl
  rcases lt_trichotomy 0 (o 2) with h|h|h
  · exact ⟨1,Or.inl rfl,by simp,by simpa [qi] using h⟩
  · have xx:o 0≠0:=by
      intro zero
      apply nz
      apply PiLp.ext
      intro j
      fin_cases j
      · exact zero
      · exact oh
      · exact h.symm
    rcases lt_or_gt_of_ne xx with neg|pos
    · exact ⟨-Complex.I,Or.inr (Or.inr (Or.inr rfl)),by simp,by simpa [Complex.mul_im,qr] using neg⟩
    · exact ⟨Complex.I,Or.inr (Or.inr (Or.inl rfl)),by simp,by simpa [Complex.mul_im,qr] using pos⟩
  · exact ⟨-1,Or.inr (Or.inl rfl),by simp,by simpa [qi] using h⟩

/-- In any oriented frame of the two lines whose upper side contains the
point, choose real base coordinate in any prescribed positive interval
and regular reflected tangent circles. All centers, norms, exclusions and
enclosure conditions refer to the original fixed ambient coordinates. -/
theorem paired_regular_tangent_circles_in_any_adapted_frame_of_the_original_plane
    {S:Set E3}(sc:S.Countable)(o:E3)(k:ℂ)(ku:‖k‖=1)
    (above:0<(k*physicalTwoAxisAmbientProjection o).im){b B:ℝ}(bp:0≤b)(bB:b<B):
    let Q:=physicalTwoAxisAmbientProjection
    ∃x∈Ioo b B,0<x ∧ (∀z∈S,(k*Q z).re≠x) ∧
      ∃R≥0,∀u v:ℝ,R≤u→u<v→∃r∈Ioo u v,0<r ∧
      let c:=trueTwoAxisPlanePoint (conj k*(⟨x,r⟩:ℂ))
      let d:=trueTwoAxisPlanePoint (conj k*(⟨x,-r⟩:ℂ))
      c 1=0 ∧ d 1=0 ∧ r<‖c‖ ∧ r<‖d‖ ∧ ‖Q o-Q c‖<r ∧
        ∀z∈S,‖Q z-Q c‖≠r ∧ ‖Q z-Q d‖≠r:=by
  intro Q
  let T:=fun z:E3=>trueTwoAxisPlanePoint (k*Q z)
  have count:(T '' S).Countable:=sc.image _
  obtain ⟨x,hx,avoid⟩:=dense_real_basepoints_avoiding_the_first_coordinates_of_a_countable_singular_set count bB
  have xp:=bp.trans_lt hx.1
  refine ⟨x,hx,xp,fun z hz=>avoid _ (mem_image_of_mem T hz),?_⟩
  obtain ⟨R,rp,w⟩:=arbitrarily_large_regular_tangent_circle_petals_enclose_every_strictly_upper_projected_singularity
    count xp.ne' (fun z hz _=>avoid z hz) (T o) above
  refine ⟨R,rp,?_⟩
  intro u v ru uv
  obtain ⟨r,hr,pos,cr,dr,enc,miss⟩:=w u v ru uv
  have kk:k*conj k=1:=by rw [Complex.mul_conj,←Complex.sq_norm,ku];norm_num
  have lens(z:ℂ):‖conj k*z‖=‖z‖:=by rw [norm_mul,norm_conj,ku,one_mul]
  have same(z:E3)(c:ℂ):‖Q z-Q (trueTwoAxisPlanePoint (conj k*c))‖=‖Q (T z)-c‖:=by
    change ‖physicalTwoAxisAmbientProjection z-physicalTwoAxisAmbientProjection (trueTwoAxisPlanePoint (conj k*c))‖=‖physicalTwoAxisAmbientProjection (trueTwoAxisPlanePoint (k*physicalTwoAxisAmbientProjection z))-c‖
    rw [physical_projection_from_the_zero_height_plane,physical_projection_from_the_zero_height_plane]
    calc
      _=‖k*(Q z-conj k*c)‖:=by rw [norm_mul,ku,one_mul]
      _=_:=by rw [mul_sub,←mul_assoc,kk,one_mul]
  have phys(y:ℝ):physicalTwoAxisAmbientProjection (coordinateToEuclidean ![x,0,y])=(⟨x,y⟩:ℂ):=rfl
  have norm(y:ℝ):‖trueTwoAxisPlanePoint (conj k*(⟨x,y⟩:ℂ))‖=‖coordinateToEuclidean ![x,0,y]‖:=by
    rw [physical_norm_on_the_zero_height_plane,lens]
    exact (physical_norm_on_the_zero_height_plane (⟨x,y⟩:ℂ)).symm
  refine ⟨r,hr,pos,rfl,rfl,(norm r).symm ▸ cr,(norm (-r)).symm ▸ dr,?_,?_⟩
  · rw [same]; simpa only [phys] using enc
  · intro z hz
    rw [same,same]
    simpa only [phys] using miss (T z) (mem_image_of_mem T hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.some_signed_quarter_turn_makes_a_nonzero_central_plane_point_strictly_upper
#print axioms TwoAxisHelicoid.Paper.paired_regular_tangent_circles_in_any_adapted_frame_of_the_original_plane
