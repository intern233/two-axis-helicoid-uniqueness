import TwoAxisHelicoid.PaperAnyHarmonicConformalDiskInAnyBoundedSpatialSlabHasBothTranslatedInteriorAndProperExteriorLogarithmicBarriers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff

/-- Cubic interpolation, with vanishing first derivative at each end. -/
def twoFaceBlend (u:ℝ):ℝ:=u^2*(3-2*u)

theorem twoFaceBlend_bounds {u:ℝ}(h:u∈Icc 0 1) :
    0≤twoFaceBlend u ∧ twoFaceBlend u≤1 ∧
    twoFaceBlend u≤3*u ∧ 1-twoFaceBlend u≤3*(1-u) ∧
    twoFaceBlend (1-u)=1-twoFaceBlend u:=by
  have sym:twoFaceBlend (1-u)=1-twoFaceBlend u:=by unfold twoFaceBlend;ring
  have helper(v:ℝ)(v0:0≤v)(v1:v≤1):0≤twoFaceBlend v ∧ twoFaceBlend v≤3*v:=by
    unfold twoFaceBlend
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith),?_⟩
    calc v^2*(3-2*v) ≤ v^2*3:=mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
         _≤3*v:=by nlinarith only [mul_nonneg v0 (sub_nonneg.mpr v1)]
  have L:=helper u h.1 h.2
  have R:=helper (1-u) (sub_nonneg.mpr h.2) (by linarith only [h.1])
  rw [sym] at R
  exact ⟨L.1,by linarith only [R.1],L.2,R.2,sym⟩

/-- The analytic logarithm used to interpolate between the two true spatial poles. -/
def twoFaceLogWeight (p q n:E3)(W C:ℝ)(x:E3):ℝ:=
  let u:=inner ℝ (x-p) n/W
  (1-twoFaceBlend u)*Real.log ‖x-p‖+twoFaceBlend u*Real.log ‖x-q‖+C*u^2

private theorem interp_upper {u r s D W C:ℝ}(hr:0<r)(hs:0<s)(hD:0≤D)(hW:0<W)
    (hC:0≤C)(hu:u∈Icc 0 1)(hclose:u≤r/W)(htri:s≤r+D):
    (1-twoFaceBlend u)*Real.log r+twoFaceBlend u*Real.log s+C*u^2≤Real.log r+3*D/W+C:=by
  have hb:=twoFaceBlend_bounds hu
  have logle:Real.log s-Real.log r≤D/r:=by
    rw [←Real.log_div hs.ne' hr.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hs hr)).trans
    rw [sub_le_iff_le_add,←div_self hr.ne',←add_div]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have coeff:twoFaceBlend u≤3*(r/W):=hb.2.2.1.trans (by linarith)
  have b:=mul_le_mul_of_nonneg_left logle hb.1
  have c:=mul_le_mul_of_nonneg_right coeff (div_nonneg hD hr.le)
  have simpl:3*(r/W)*(D/r)=3*D/W:=by field_simp
  rw [simpl] at c
  have u2:u^2≤1:=by nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hu.2),hu.2]
  linarith only [b,c,mul_le_mul_of_nonneg_left u2 hC]

/-- Everywhere in the open slab this positive radius is bounded above by a
fixed multiple of both true distances, including near either face puncture and at infinity. -/
theorem twoFaceWeight_dominated_by_both_true_pole_distances
    (p q n:E3)(unit:‖n‖=1)(W C:ℝ)(width:W=inner ℝ (q-p) n)(wp:0<W)(cpos:0≤C)
    (x:E3)(slab:inner ℝ (x-p) n∈Ioo 0 W):
    let k:=Real.exp (3*‖p-q‖/W+C)
    0<Real.exp (twoFaceLogWeight p q n W C x) ∧
      Real.exp (twoFaceLogWeight p q n W C x)≤k*min ‖x-p‖ ‖x-q‖:=by
  let u:=inner ℝ (x-p) n/W
  have hu0:0<u:=div_pos slab.1 wp
  have hu1:u<1:=(div_lt_one wp).mpr slab.2
  have uh:u∈Icc 0 1:=⟨hu0.le,hu1.le⟩
  have Hq:inner ℝ (q-x) n=W-inner ℝ (x-p) n:=by rw [width,←inner_sub_left];congr 1;abel
  have ur:u≤‖x-p‖/W:=div_le_div_of_nonneg_right (by simpa only [unit,mul_one] using real_inner_le_norm (x-p) n) wp.le
  have us:1-u≤‖x-q‖/W:=by
    have hp:=real_inner_le_norm (q-x) n
    rw [unit,mul_one,Hq,norm_sub_rev q x] at hp
    change 1-inner ℝ (x-p) n/W≤_
    rw [←div_self wp.ne',←sub_div]
    exact div_le_div_of_nonneg_right hp wp.le
  have r:0<‖x-p‖:=by by_contra! z;have:=div_nonpos_of_nonpos_of_nonneg z wp.le;linarith
  have s:0<‖x-q‖:=by by_contra! z;have:=div_nonpos_of_nonpos_of_nonneg z wp.le;linarith
  have tri1:‖x-q‖≤‖x-p‖+‖p-q‖:=by simpa only [←dist_eq_norm] using dist_triangle x p q
  have tri2:‖x-p‖≤‖x-q‖+‖p-q‖:=by simpa only [←dist_eq_norm,dist_comm q p] using dist_triangle x q p
  have lo:=interp_upper r s (norm_nonneg (p-q)) wp cpos uh ur tri1
  have hi:(1-twoFaceBlend u)*Real.log ‖x-p‖+twoFaceBlend u*Real.log ‖x-q‖≤Real.log ‖x-q‖+3*‖p-q‖/W:=by
    have raw:=interp_upper s r (norm_nonneg (p-q)) wp (le_refl (0:ℝ)) (u:=1-u) ⟨by linarith,by linarith⟩ us tri2
    rw [(twoFaceBlend_bounds uh).2.2.2.2] at raw
    linarith
  have u2:u^2≤1:=by nlinarith only [mul_nonneg uh.1 (sub_nonneg.mpr uh.2),uh.2]
  intro k
  refine ⟨Real.exp_pos _,?_⟩
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le,le_min_iff]
  have exp_le (v:ℝ)(vp:0<v)(bound:twoFaceLogWeight p q n W C x≤Real.log v+3*‖p-q‖/W+C):
      Real.exp (twoFaceLogWeight p q n W C x)≤k*v:=by
    calc _≤Real.exp ((3*‖p-q‖/W+C)+Real.log v):=Real.exp_le_exp.mpr (by linarith)
         _=k*v:=by rw [Real.exp_add,Real.exp_log vp]
  exact ⟨exp_le _ r lo,exp_le _ s (by change (1-twoFaceBlend u)*_+twoFaceBlend u*_+C*u^2≤_;linarith only [hi,mul_le_mul_of_nonneg_left u2 cpos])⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.twoFaceBlend_bounds
#print axioms TwoAxisHelicoid.Paper.twoFaceWeight_dominated_by_both_true_pole_distances
