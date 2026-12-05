import TwoAxisHelicoid.PaperTheAdaptedTangentPetalGivesAnActualOnceTraversedRegularBasedPathInOneOpenHalfplane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix InnerProductSpace
open scoped Topology Matrix ComplexConjugate RealInnerProductSpace ContDiff

theorem the_zero_height_two_axis_plane_is_smooth : ContDiff ℝ ∞ trueTwoAxisPlanePoint:=by
  apply coordinateToEuclidean.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff
  · exact contDiff_const
  · exact Complex.imCLM.contDiff

/-- The tangent-petal construction in the fixed original coordinates,
including its axis, strict interior side, regular plane path, uniform
clearance from the origin, exact one-turn parameter, and enclosing disk. -/
theorem every_nonzero_point_in_a_countable_central_singular_set_admits_a_regular_single_turn_petal_on_an_actual_axis
    {S:Set E3}(sc:S.Countable)(o:E3)(oh:o 1=0)(nz:o≠0):
    let Q:=physicalTwoAxisAmbientProjection
    let X:=trueTwoAxisPlanePoint
    ∃(j:Fin 3)(σ:ℝ)(c:E3)(r:ℝ)(γ:C(unitInterval,ℂ))(e:OrientationCircle ≃ₜ sphere (0:ℂ) 1),
      (j=0 ∨ j=2) ∧ σ≠0 ∧ c 1=o 1 ∧ 0<r ∧ r<‖c‖ ∧ ‖Q o-Q c‖<r ∧
      γ 1=γ 0 ∧ X (γ 0) j=0 ∧
      (∀t,inner ℝ (X (γ t)) e2=0 ∧ X (γ t)∉S) ∧
      (∀t,‖c‖-r≤‖γ t‖) ∧
      (∀t:unitInterval,γ t=Q c+r • (e ((t.1:ℝ):OrientationCircle):ℂ)) ∧
      ∀t∈Ioo (0:unitInterval) 1,0<σ*(X (γ t)) j:=by
  intro Q X
  obtain ⟨k,frame,ku,above⟩:=some_signed_quarter_turn_makes_a_nonzero_central_plane_point_strictly_upper o oh nz
  obtain ⟨x,_,_,_,R,_,pick⟩:=paired_regular_tangent_circles_in_any_adapted_frame_of_the_original_plane sc o k ku above
    (b:=1) (B:=2) (by norm_num) (by norm_num)
  obtain ⟨r,_,rp,_,_,fit,_,enc,clear⟩:=pick R (R+1) le_rfl (by linarith)
  let center:=conj k*(⟨x,r⟩:ℂ)
  let c:=X center
  have qc:Q c=center:=physical_projection_from_the_zero_height_plane _
  obtain ⟨γ,e,base,loop,edge,rim,upper⟩:=the_rotated_tangent_petal_has_a_single_turn_in_one_open_halfplane_from_its_axis_base k ku x rp
  have coordinates:∃(j:Fin 3)(σ:ℝ),(j=0 ∨ j=2) ∧ σ≠0 ∧
      ∀w:ℂ,(k*w).im=σ*(X w) j:=by
    rcases frame with rfl|rfl|rfl|rfl
    · exact ⟨2,1,Or.inr rfl,one_ne_zero,fun w=>by simp; rfl⟩
    · exact ⟨2,-1,Or.inr rfl,neg_ne_zero.mpr one_ne_zero,fun w=>by simp; rfl⟩
    · exact ⟨0,1,Or.inl rfl,one_ne_zero,fun w=>by simp [Complex.mul_im]; rfl⟩
    · exact ⟨0,-1,Or.inl rfl,neg_ne_zero.mpr one_ne_zero,fun w=>by simp [Complex.mul_im]; rfl⟩
  obtain ⟨j,σ,axis,nn,read⟩:=coordinates
  have kk:k*conj k=1:=by rw [Complex.mul_conj,←Complex.sq_norm,ku];norm_num
  have b0:σ*(X (γ 0)) j=0:=by rw [←read,base,←mul_assoc,kk,one_mul,Complex.ofReal_im]
  refine ⟨j,σ,c,r,γ,e,axis,nn,oh.symm,rp,fit,enc,loop,(mul_eq_zero.mp b0).resolve_left nn,?_,?_,?_,?_⟩
  · intro t
    refine ⟨?_,?_⟩
    · simp [X,trueTwoAxisPlanePoint,e2,PiLp.inner_apply,Fin.sum_univ_three]
    · intro hs
      have ce:‖Q (X (γ t))-Q c‖≠r:=(clear (X (γ t)) hs).1
      rw [qc,show Q (X (γ t))=γ t from physical_projection_from_the_zero_height_plane _] at ce
      exact ce (rim t)
  · intro t
    have tri:=norm_le_norm_add_norm_sub (γ t) center
    rw [rim t] at tri
    rw [show ‖c‖=‖center‖ from physical_norm_on_the_zero_height_plane _]
    linarith only [tri]
  · intro t
    rw [qc];exact edge t
  · intro t ht
    rw [←read];exact upper t ht
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_zero_height_two_axis_plane_is_smooth
#print axioms TwoAxisHelicoid.Paper.every_nonzero_point_in_a_countable_central_singular_set_admits_a_regular_single_turn_petal_on_an_actual_axis
