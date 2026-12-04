import TwoAxisHelicoid.PaperDownwardRayControlConstants
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- For every definite tilt choose a length, a subdivision, and an annulus
independent of the surface and its scale. A tangent segment stays clear of
the puncture and ends a full spatial radius below the plane, even with the
accumulated curvature error. -/
theorem tilted_frame_segment_has_annular_clearance {η:ℝ} (ep:0<η) :
    ∃ (N:ℕ) (d K L a:ℝ),0<N ∧ 0<d ∧ 0<K ∧ 0<L ∧ 0<a ∧
      (N:ℝ)*d=L ∧ 8*d≤a ∧ ∀ (F:ℂ→ₗᵢ[ℝ]SurfaceEuclideanSpace)
      (f:SurfaceEuclideanSpace→L[ℝ]ℝ),‖f‖≤1 → ∀ p b:SurfaceEuclideanSpace,
      let r:=dist p b
      0<r → ∀ u:ℂ,‖u‖=1 → f (F u)≤ -η →
      ∃ z:ℂ,‖z‖=d*r ∧
        let h:=‖z‖
        let E:=(N:ℝ)^2*(K/r*h^2)
        (∀ j:ℕ,j<N → a*r+h+E≤dist (p+(j:ℝ) • F z) b ∧
          dist (p+(j:ℝ) • F z) b+h+E≤(L+2)*r) ∧
        ∀ q:SurfaceEuclideanSpace,‖q-(p+(N:ℝ) • F z)‖≤E → f (q-b)≤ -r := by
  obtain ⟨c,cp,ray⟩:=tilted_plane_has_downward_ray_away_from_origin (E:=SurfaceEuclideanSpace) ep
  obtain ⟨N,d,K,L,a,np,dp,kp,ap,_,nd,travel,stepBound,low,high,tiny⟩:=downward_ray_step_constants cp ep
  have lp:0<L:=nd ▸ mul_pos (by exact_mod_cast np) dp
  refine ⟨N,d,K,L,a,np,dp,kp,lp,ap,nd,?_,?_⟩
  · assumption
  intro F f fn p b r rp u hu tilt
  let e:=r⁻¹ • (p-b)
  have nr:‖p-b‖=r:=(dist_eq_norm p b).symm
  have en:‖e‖=1:=by rw [show ‖e‖=‖r⁻¹‖*‖p-b‖ by exact norm_smul _ _,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),nr,inv_mul_cancel₀ rp.ne']
  obtain ⟨v,vn,deep,safe⟩:=ray F f fn e en u hu tilt
  let z:ℂ:=(d*r) • v
  have lens:‖z‖=d*r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos dp rp),vn,mul_one]
  let E₀:=(N:ℝ)^2*(K*d^2)
  have err:(N:ℝ)^2*(K/r*‖z‖^2)=E₀*r:=by rw [lens];dsimp only [E₀];field_simp
  refine ⟨z,lens,?_,?_⟩
  · intro j jn
    let s:ℝ:=(j:ℝ)*d
    have sn:0≤s:=mul_nonneg (Nat.cast_nonneg _) dp.le
    have sl:s≤L:=nd ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jn.le) dp.le
    have normv:‖F v‖=1:=(F.norm_map v).trans vn
    have rad:dist (p+(j:ℝ) • F z) b=r*‖e+s • F v‖:=by
      rw [dist_eq_norm,rescale_framespace_ray F p b rp d (j:ℝ) v,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    have maxr:‖e+s • F v‖≤1+s:=by
      simpa only [en,norm_smul,Real.norm_eq_abs,abs_of_nonneg sn,normv,mul_one] using norm_add_le e (s • F v)
    change a*r+‖z‖+_≤_ ∧ _+‖z‖+_≤_
    rw [rad,err,lens]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low rp.le,mul_le_mul_of_nonneg_left (safe s sn) rp.le,show E₀=(N:ℝ)^2*(K*d^2) from rfl]
    · nlinarith only [mul_le_mul_of_nonneg_right high rp.le,mul_le_mul_of_nonneg_left (maxr.trans (by linarith : 1+s≤1+L)) rp.le,show E₀=(N:ℝ)^2*(K*d^2) from rfl]
  · intro q hq
    change ‖q-(p+(N:ℝ) • F z)‖≤(N:ℝ)^2*(K/r*‖z‖^2) at hq
    rw [err] at hq
    let y:=p+(N:ℝ) • F z
    have cap (x:SurfaceEuclideanSpace):f x≤‖x‖:=by
      apply (le_abs_self _).trans
      exact (f.le_opNorm x).trans ((mul_le_mul_of_nonneg_right fn (norm_nonneg x)).trans_eq (one_mul _))
    have yform:y-b=r • (e+L • F v):=by rw [←nd];exact rescale_framespace_ray F p b rp d (N:ℝ) v
    have split:q-b=(q-y)+(y-b):=by abel
    rw [split,map_add,yform,map_smul,map_add,f.map_smul L (F v)]
    simp only [smul_eq_mul]
    have gap:f (q-y)≤E₀*r:=(cap _).trans hq
    have h0:f e≤1:=(cap _).trans_eq en
    have dh:L*f (F v)≤L*(-η/2):=mul_le_mul_of_nonneg_left deep lp.le
    have h1:f e+L*f (F v)≤ -2:=by linarith
    have et:E₀*r≤(1/4)*r:=mul_le_mul_of_nonneg_right tiny rp.le
    linarith [mul_le_mul_of_nonneg_left h1 rp.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.tilted_frame_segment_has_annular_clearance
