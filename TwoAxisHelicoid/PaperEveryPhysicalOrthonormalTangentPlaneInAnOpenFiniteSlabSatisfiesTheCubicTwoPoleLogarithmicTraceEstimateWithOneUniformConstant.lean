import TwoAxisHelicoid.PaperTheNormalizedTwoFaceWeightHasNonnegativeTraceOnBothHalvesWithOneCommonExplicitConvexCorrection
import TwoAxisHelicoid.PaperExactTangentProjectionAndInverseRadiusDifferenceBoundsForThePhysicalTwoPoleWeightOnAGenuineOrthonormalMinimalTangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

/-- Genuine spatial vectors verify all the inequalities used in the scalar
absorption. No curvature, graph, or tangent-angle assumption enters. -/
theorem cubic_two_face_weight_trace_nonnegative_on_every_true_orthonormal_tangent_plane
    (x p q n a b:E3)(nu:‖n‖=1)(au:‖a‖=1)(bu:‖b‖=1)(ab:⟪a,b⟫=0)
    (W:ℝ)(width:W=⟪q-p,n⟫)(wp:0<W)(slab:⟪x-p,n⟫∈Ioo 0 W):
    let v:=x-p; let w:=x-q
    let r:=‖v‖; let s:=‖w‖
    let u:=⟪v,n⟫/W; let T:=twoFaceTangentPart a b
    let P:=‖v-T v‖/r^2; let Q:=‖w-T w‖/s^2; let g:=‖T n‖/W
    let m:=⟪T n,(s^2)⁻¹ • w-(r^2)⁻¹ • v⟫/W
    0≤(1-twoFaceBlend u)*(2*P^2)+twoFaceBlend u*(2*Q^2)+2*(6*u*(1-u))*m+
      (6-12*u)*(Real.log s-Real.log r)*g^2+2*twoFaceConvexCorrection W ‖p-q‖*g^2:=by
  intro v w r s u T P Q g m
  have hu0:0<u:=div_pos slab.1 wp
  have hu1:u<1:=(div_lt_one wp).mpr slab.2
  have h₁:W*u=⟪v,n⟫:=by dsimp only [u];field_simp
  have h₂:W*(1-u)= -⟪w,n⟫:=by
    rw [mul_sub,mul_one,h₁,width,←inner_sub_left,←inner_neg_left]
    congr 1
    dsimp only [v,w]
    abel
  have hv:0<⟪v,n⟫:=slab.1
  have hw:⟪w,n⟫<0:=by linarith only [h₂,mul_pos wp (sub_pos.mpr hu1)]
  have vn:v≠0:=fun zero=>by rw [zero,inner_zero_left] at hv;exact lt_irrefl _ hv
  have wn:w≠0:=fun zero=>by rw [zero,inner_zero_left] at hw;exact lt_irrefl _ hw
  have rp:0<r:=norm_pos_iff.mpr vn
  have sp:0<s:=norm_pos_iff.mpr wn
  have nearP:W*u ≤ r:=by rw [h₁];simpa only [nu,mul_one] using real_inner_le_norm v n
  have nearQ:W*(1-u) ≤ s:=by rw [h₂,←abs_of_neg hw];simpa only [nu,mul_one] using abs_real_inner_le_norm w n
  have T₁:=twoFaceTangentPart_height_bound au bu ab nu v
  have T₂:=twoFaceTangentPart_height_bound au bu ab nu w
  have rp':r^2*P=‖v-T v‖:=by dsimp only [P];field_simp
  have sp':s^2*Q=‖w-T w‖:=by dsimp only [Q];field_simp
  have normg:W*g=‖T n‖:=by dsimp only [g];field_simp
  have origP:W*u ≤ r^2*P+W*r*g:=by rw [h₁,rp'];rw [abs_of_pos hv] at T₁;change ⟪v,n⟫ ≤ ‖v-T v‖+r*‖T n‖ at T₁;rw [←normg] at T₁;linarith
  have origQ:W*(1-u) ≤ s^2*Q+W*s*g:=by rw [h₂,sp'];rw [abs_of_neg hw] at T₂;change -⟪w,n⟫ ≤ ‖w-T w‖+s*‖T n‖ at T₂;rw [←normg] at T₂;linarith
  let Y:=(s^2)⁻¹ • w-(r^2)⁻¹ • v
  have normY:‖Y‖=‖p-q‖/(r*s):=spatial_two_pole_inverse_radius_gradient_difference x p q (sub_ne_zero.mp vn) (sub_ne_zero.mp wn)
  have mx:abs m ≤ g*(‖p-q‖/(r*s)):=by
    have bound:=abs_real_inner_le_norm (T n) Y
    rw [normY,←normg] at bound
    change |⟪T n,Y⟫/W| ≤ _
    rw [abs_div,abs_of_pos wp,div_le_iff₀ wp]
    linarith only [bound]
  apply cubic_two_face_weight_absorbs_mixed_terms_throughout_the_whole_slab wp (norm_nonneg _) rp sp
    ⟨hu0.le,hu1.le⟩ (div_nonneg (norm_nonneg _) wp.le) (div_nonneg (norm_nonneg _) (sq_nonneg _))
    (div_nonneg (norm_nonneg _) (sq_nonneg _)) nearP nearQ _ _ origP origQ mx le_rfl le_rfl
  · simpa only [r,s,v,w,←dist_eq_norm,dist_comm q p] using dist_triangle x q p
  · simpa only [r,s,v,w,←dist_eq_norm] using dist_triangle x p q
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cubic_two_face_weight_trace_nonnegative_on_every_true_orthonormal_tangent_plane
