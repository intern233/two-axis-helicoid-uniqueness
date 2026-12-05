import TwoAxisHelicoid.PaperEveryOpenConjugateWindowOfEveryNoncentralAffineGapLeafOfAnUnmarkedBlowdownContainsAnIntervalRevisitedByOneGenuineCoherentOrbitOnEachPrescribedEnclosingRegularCircle
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAllGenuineFlatHeightsOfEveryActualBlowdownAreExactlyItsSingularHeightsWithAUniqueTrueCurvatureSingularityOnEveryNoncentralPlane
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem each_oriented_affine_face_round_return_has_actual_marked_continuous_full_turns_with_one_fixed_angular_increment
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n x:E3}{h₀:ℝ}
    (flat:IsFlatBlowdownPlane D.atlas n h₀){R η:ℝ}(β:C(unitInterval,E3))(y:ℕ→E3)
    (mem:∀i,y i∈D.atlas.leaf x)
    (proj:∀t:unitInterval,concentrationPlaneProjection flat.1 (β t)=R • orientationRay (t.val:OrientationCircle))
    (hist:(∀i,D.affinePositiveFacePathReturn flat β η (y i) (y (i+1))) ∨ (∀i,D.affinePositiveFacePathReturn flat β η (y (i+1)) (y i))):
    ∃k:ℝ,|k|=2*Real.pi ∧ ∃γ:ℕ→C(unitInterval,E3),∀i,γ i 0=y i ∧ γ i 1=y (i+1) ∧
      ∀t,γ i t∈D.atlas.leaf x ∧ concentrationPlaneProjection flat.1 (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
  let P:=concentrationPlaneProjection flat.1
  have leaf(i:ℕ):D.atlas.leaf (y i)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun d=>Set.disjoint_left.mp d (D.atlas.mem_leaf_self _) (mem i)
  have ray(t:ℝ):R • orientationRay (t:OrientationCircle)=Complex.exp ((((2*Real.pi)*t:ℝ):ℂ)*I)*(R:ℂ):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,Complex.real_smul]
    rw [mul_comm (R:ℂ)]
  have rev(t:unitInterval):P (β (unitInterval.symm t))=Complex.exp ((((-(2*Real.pi))*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
    rw [show P (β (unitInterval.symm t))=_ from proj _]
    change R • orientationRay ((1-t.val:ℝ):OrientationCircle)=_
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub,←AddCircle.coe_neg,ray]
    congr 2
    push_cast
    ring
  rcases hist with h|h
  · choose γ start finish path using h
    exact ⟨2*Real.pi,abs_of_pos (by positivity),γ,fun i=>⟨start i,finish i,fun t=>⟨leaf i ▸ (path i t).2.1,(path i t).2.2.1.trans ((proj t).trans (ray t.val))⟩⟩⟩
  · choose γ start finish path using h
    let δ(i:ℕ):C(unitInterval,E3):=⟨(γ i) ∘ unitInterval.symm,(γ i).continuous.comp unitInterval.continuous_symm⟩
    refine ⟨-(2*Real.pi),by rw [abs_neg,abs_of_pos (by positivity)],δ,?_⟩
    intro i
    refine ⟨by simpa [δ] using finish i,by simpa [δ] using start i,?_⟩
    intro t
    exact ⟨leaf (i+1) ▸ (path i (unitInterval.symm t)).2.1,(path i (unitInterval.symm t)).2.2.1.trans (rev t)⟩

/-- All sufficiently large specified radii work for the same affine plane. -/
theorem each_noncentral_flat_face_has_one_actual_pole_and_at_every_radius_strictly_beyond_its_projection_its_entire_origin_centered_physical_circle_is_regular
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}{h₀:ℝ}
    (central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀)(nc:h₀≠0):
    let P:=concentrationPlaneProjection flat.1
    ∃w∈D.P,inner ℝ w n=h₀ ∧ (∀v∈D.P,inner ℝ v n=h₀→v=w) ∧
      ∀R:ℝ,‖P w‖<R→∃σ:C(Circle,E3),∀u,σ u∉D.P ∧ inner ℝ n (σ u)=h₀ ∧ P (σ u)=R • (u:ℂ):=by
  intro P
  obtain ⟨i,core,_⟩:=(D.hits 0 (D.inside D.origin) univ univ_mem).exists
  obtain ⟨_,unique⟩:=in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin central
  obtain ⟨w,⟨ws,wh⟩,only⟩:=unique h₀ nc flat
  refine ⟨w,ws,wh,fun v vs vh=>only _ ⟨vs,vh⟩,?_⟩
  intro R big
  have rp:0<R:=(norm_nonneg _).trans_lt big
  let J:=concentrationPlaneInclusion flat.1
  let σ:C(Circle,E3):=⟨fun u=>J (R • (u:ℂ))+h₀ • n,(J.continuous.comp (show Continuous (fun u:Circle=>R • (u:ℂ)) by fun_prop)).add continuous_const⟩
  refine ⟨σ,?_⟩
  intro u
  have pr:P (σ u)=R • (u:ℂ):=by
    change concentrationPlaneProjection flat.1 (concentrationPlaneInclusion flat.1 (R • (u:ℂ))+h₀ • n)=_
    rw [map_add,(concentrationPlaneProjection_properties flat.1).1,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero]
  have ort:inner ℝ (J (R • (u:ℂ))) n=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 (R • (u:ℂ))).property
  have ht:inner ℝ (σ u) n=h₀:=by
    change inner ℝ (J (R • (u:ℂ))+h₀ • n) n=h₀
    rw [inner_add_left,ort,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1]
    ring
  refine ⟨?_,(real_inner_comm (σ u) n).trans ht,pr⟩
  intro sing
  have same:=only (σ u) ⟨sing,ht⟩
  have len:‖P (σ u)‖=R:=by rw [pr,norm_smul,Real.norm_of_nonneg rp.le];simp
  rw [same] at len
  exact big.ne len

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.each_oriented_affine_face_round_return_has_actual_marked_continuous_full_turns_with_one_fixed_angular_increment
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.each_noncentral_flat_face_has_one_actual_pole_and_at_every_radius_strictly_beyond_its_projection_its_entire_origin_centered_physical_circle_is_regular
