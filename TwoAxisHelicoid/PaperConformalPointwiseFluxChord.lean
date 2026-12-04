import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- At each base point, nondegenerate conformal speed and a
speed-bounded scalar differential imply a uniform scalar-to-physical
chord bound on a sufficiently small neighborhood. -/
theorem conformal_pointwise_physical_chord_bound (Z:ℂ→E3)(h:ℂ→ℝ){z:ℂ}
    (A:ℂ→L[ℝ]E3)(B:ℂ→L[ℝ]ℝ)(a:ℝ)(ap:0<a)
    (dZ:HasFDerivAt Z A z)(dh:HasFDerivAt h B z)
    (speed:∀v:ℂ,‖A v‖=a*‖v‖)(bd:∀v:ℂ,‖B v‖≤a*‖v‖):
    ∀ᶠ w in 𝓝 z,|h w-h z|≤4*dist (Z w) (Z z):=by
  have eZ:=dZ.isLittleO.bound (half_pos ap)
  have eh:=dh.isLittleO.bound ap
  filter_upwards [eZ,eh] with w small₁ small₂
  have b:=bd (w-z)
  have t:=norm_le_norm_add_norm_sub (B (w-z)) (h w-h z)
  have q:=norm_le_norm_add_norm_sub (Z w-Z z) (A (w-z))
  rw [norm_sub_rev (B _) (h w-h z)] at t
  change ‖Z w-Z z-A (w-z)‖≤a/2*‖w-z‖ at small₁
  change ‖h w-h z-B (w-z)‖≤a*‖w-z‖ at small₂
  rw [speed] at q
  rw [dist_eq_norm,←Real.norm_eq_abs]
  linarith
     
/-- The imaginary part of every holomorphic height primitive is
locally bounded by four times the physical chord length, on a
regular embedded parameter disk. -/
theorem regular_disk_height_conjugate_local_chord
    (Z:ℂ→E3)(F:ℂ→ℂ)(m:E3)(unit:‖m‖=1)
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(re:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m)
    {z:ℂ}(hz:z∈complexUnitDisk):∀ᶠ w in 𝓝 z,|(F w).im-(F z).im|≤4*dist (Z w) (Z z):=by
  let A:=fderiv ℝ Z z
  let h:=Complex.imCLM ∘ F
  let B:=fderiv ℝ h z
  let a:=‖A 1‖
  have ap:0<a:=norm_pos_iff.mpr (fun eq=>one_ne_zero ((geo _ hz).2.2 (eq.trans A.map_zero.symm)))
  have speed:=complex_linear_parameter_conformal_speed A (geo _ hz).2.1.1 (geo _ hz).2.1.2
  have dZ:HasFDerivAt Z A z:=((geo _ hz).1.1.differentiableAt (by simp)).hasFDerivAt
  have dh:HasFDerivAt h B z:=(Complex.imCLM.differentiableAt.comp z ((an z hz).differentiableAt.restrictScalars ℝ)).hasFDerivAt
  let T:=innerSL ℝ m
  have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
  have eq:Complex.reCLM ∘ F=ᶠ[𝓝 z] T ∘ Z:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (re _ hw).trans (act _).symm
  have bd(v:ℂ):‖B v‖≤a*‖v‖:=by
    have hx:=holomorphic_conjugate_real_derivative (an _ hz).differentiableAt eq v
    change B v= -fderiv ℝ (T ∘ Z) z (I*v) at hx
    rw [(T.hasFDerivAt.comp z dZ).fderiv] at hx
    rw [hx,ContinuousLinearMap.comp_apply,act,norm_neg,Real.norm_eq_abs]
    calc
      _≤‖A (I*v)‖*‖m‖:=abs_real_inner_le_norm _ _
      _=a*‖v‖:=by rw [speed,unit,mul_one,norm_mul,Complex.norm_I,one_mul]
  exact conformal_pointwise_physical_chord_bound Z h A B a ap dZ dh speed bd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_pointwise_physical_chord_bound
#print axioms TwoAxisHelicoid.Paper.regular_disk_height_conjugate_local_chord
