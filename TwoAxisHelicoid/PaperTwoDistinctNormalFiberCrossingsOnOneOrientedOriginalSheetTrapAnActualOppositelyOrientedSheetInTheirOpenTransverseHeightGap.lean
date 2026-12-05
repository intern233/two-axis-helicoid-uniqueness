import TwoAxisHelicoid.PaperARealSegmentBetweenTwoPositiveCrossingsOnAnyOriginalPuncturedTorusHitsTheOtherNormalSide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology
theorem two_distinct_material_hits_in_one_transverse_normal_fiber_with_the_same_orientation_force_an_oppositely_oriented_hit_strictly_between_their_actual_heights
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {y n:E3}{p q:s.carrier}{b d:ℝ}(diff:b≠d):
    let X:=coordinateToEuclidean ∘ s.position
    let ν:=fun q:s.carrier=>inner ℝ n (N (X q))
    a • X p=y+b • n → a • X q=y+d • n → 0<ν p*ν q →
    (∀w:s.carrier,∀e∈Ioo (min b d) (max b d),a • X w=y+e • n → ν w≠0) →
    ∃w:s.carrier,∃e∈Ioo (min b d) (max b d),a • X w=y+e • n ∧ ν p*ν w<0:=by
  intro X ν left right pos trans
  let factor:=a⁻¹*(d-b)
  have nz:factor≠0:=mul_ne_zero (inv_ne_zero ap.ne') (sub_ne_zero.mpr diff.symm)
  have chord:X q-X p=factor • n:=by
    apply (smul_right_injective E3 ap.ne')
    change a • (X q-X p)=a • (factor • n)
    rw [smul_sub,left,right,smul_smul,show a*factor=d-b from by dsimp only [factor];field_simp,sub_smul]
    abel
  have ang(w:s.carrier):inner ℝ (X q-X p) (N (X w))=factor*ν w:=by rw [chord,real_inner_smul_left]
  have prod(w:s.carrier):inner ℝ (X q-X p) (N (X p))*inner ℝ (X q-X p) (N (X w))=factor^2*(ν p*ν w):=by rw [ang,ang];ring
  obtain ⟨u,hu,w,eq,opp⟩:=interior_original_material_with_opposite_or_zero_normal_component_between_two_same_sign_spatial_crossings s normal p q ((prod q).symm ▸ mul_pos (sq_pos_of_ne_zero nz) pos)
  let e:=(1-u)*b+u*d
  have bds:e∈Ioo (min b d) (max b d):=by
    rcases lt_or_gt_of_ne diff with less|less
    · rw [min_eq_left less.le,max_eq_right less.le]
      exact ⟨by dsimp [e];nlinarith only [mul_pos hu.1 (sub_pos.mpr less)],by dsimp [e];nlinarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr less)]⟩
    · rw [min_eq_right less.le,max_eq_left less.le]
      exact ⟨by dsimp [e];nlinarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr less)],by dsimp [e];nlinarith only [mul_pos hu.1 (sub_pos.mpr less)]⟩
  have position:a • X w=y+e • n:=by
    change X w=X p+u • (X q-X p) at eq
    rw [eq,smul_add,smul_comm a u,smul_sub,right,left]
    module
  change inner ℝ (X q-X p) (N (X p))*inner ℝ (X q-X p) (N (X w))≤0 at opp
  rw [prod] at opp
  have le:=nonpos_of_mul_nonpos_right opp (sq_pos_of_ne_zero nz)
  have pn:ν p≠0:=fun zero=>by rw [zero,zero_mul] at pos;exact pos.false
  exact ⟨w,e,bds,position,lt_of_le_of_ne le (mul_ne_zero pn (trans w e bds position))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_distinct_material_hits_in_one_transverse_normal_fiber_with_the_same_orientation_force_an_oppositely_oriented_hit_strictly_between_their_actual_heights
