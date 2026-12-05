import TwoAxisHelicoid.PaperPhysicalLogRadiusExactTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

def twoFaceTangentPart (a b v:E3):E3:=⟪v,a⟫ • a + ⟪v,b⟫ • b

theorem twoFaceTangentPart_algebra {a b:E3}(au:‖a‖=1)(bu:‖b‖=1)(ab:⟪a,b⟫=0)(v w:E3):
    let T:=twoFaceTangentPart a b
    ⟪T v,w⟫=⟪v,a⟫*⟪w,a⟫+⟪v,b⟫*⟪w,b⟫ ∧
      ‖T v‖^2=⟪v,a⟫^2+⟪v,b⟫^2 ∧
      ‖v-T v‖^2=‖v‖^2-(⟪v,a⟫^2+⟪v,b⟫^2) ∧
      ⟪v,T w⟫=⟪T v,w⟫:=by
  intro T
  have prod (x y:E3):⟪T x,y⟫=⟪x,a⟫*⟪y,a⟫+⟪x,b⟫*⟪y,b⟫:=by
    dsimp only [T,twoFaceTangentPart]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm a y,real_inner_comm b y]
  have along (x:E3):⟪T x,a⟫=⟪x,a⟫ ∧ ⟪T x,b⟫=⟪x,b⟫:=by
    have ba:⟪b,a⟫=0:=(real_inner_comm a b).trans ab
    simp only [prod,real_inner_self_eq_norm_sq,au,bu,ab,ba,one_pow,mul_one,mul_zero,zero_add,add_zero,and_self]
  have len:‖T v‖^2=⟪v,a⟫^2+⟪v,b⟫^2:=by
    rw [←real_inner_self_eq_norm_sq,prod,(along v).1,(along v).2]
    ring
  refine ⟨prod v w,len,?_,?_⟩
  · rw [norm_sub_sq_real,len,real_inner_comm (T v) v,prod];ring
  · rw [real_inner_comm (T w) v,prod,prod];ring

theorem twoFaceTangentPart_height_bound {a b n:E3}(au:‖a‖=1)(bu:‖b‖=1)(ab:⟪a,b⟫=0)
    (nu:‖n‖=1)(v:E3):
    |⟪v,n⟫| ≤ ‖v-twoFaceTangentPart a b v‖+‖v‖*‖twoFaceTangentPart a b n‖:=by
  let T:=twoFaceTangentPart a b
  have eq:⟪v,n⟫=⟪v-T v,n⟫+⟪v,T n⟫:=by rw [inner_sub_left,(twoFaceTangentPart_algebra au bu ab v n).2.2.2];ring
  rw [eq]
  apply (abs_add_le _ _).trans
  have one:=abs_real_inner_le_norm (v-T v) n
  rw [nu,mul_one] at one
  exact add_le_add one (abs_real_inner_le_norm v (T n))

theorem spatial_two_pole_inverse_radius_gradient_difference (x p q:E3)(xp:x≠p)(xq:x≠q):
    ‖(‖x-q‖^2)⁻¹ • (x-q)-(‖x-p‖^2)⁻¹ • (x-p)‖=‖p-q‖/(‖x-p‖*‖x-q‖):=by
  have d:=dist_div_norm_sq_smul (sub_ne_zero.mpr xq) (sub_ne_zero.mpr xp) (1:ℝ)
  rw [dist_eq_norm,dist_eq_norm,show x-q-(x-p)=p-q by abel] at d
  simpa only [one_div,←inv_pow,one_pow,div_eq_inv_mul,mul_one,mul_comm ‖x-q‖ ‖x-p‖] using d

theorem translated_physical_log_radius_derivative {Z:ℂ→E3}{z:ℂ}(hm:HarmonicAt Z z)
    (p:E3)(off:Z z≠p)(v:ℂ):
    planePartial v (fun w=>Real.log ‖Z w-p‖) z=
      ⟪(‖Z z-p‖^2)⁻¹ • (Z z-p),fderiv ℝ Z z v⟫:=by
  let V:=fun w=>Z w-p
  have dv:HasFDerivAt V (fderiv ℝ Z z) z:=(hm.1.differentiableAt two_ne_zero).hasFDerivAt.sub_const p
  have hd:=dv.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
  have rewriteLog:(fun w=>Real.log ‖Z w-p‖)=fun w=>(1/2:ℝ)*Real.log (‖V w‖^2):=by
    funext w
    rw [Real.log_pow];dsimp [V];ring
  rw [rewriteLog]
  have linear:=hd.const_mul (1/2:ℝ)
  change fderiv ℝ _ z v=_
  rw [linear.fderiv,real_inner_smul_left]
  simp only [two_smul,smul_apply,_root_.add_apply,smul_eq_mul]
  change (1/2:ℝ)*((‖V z‖^2)⁻¹*(⟪V z,fderiv ℝ Z z v⟫+⟪V z,fderiv ℝ Z z v⟫))=_
  dsimp only [V]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.twoFaceTangentPart_algebra
#print axioms TwoAxisHelicoid.Paper.twoFaceTangentPart_height_bound
#print axioms TwoAxisHelicoid.Paper.spatial_two_pole_inverse_radius_gradient_difference
#print axioms TwoAxisHelicoid.Paper.translated_physical_log_radius_derivative
