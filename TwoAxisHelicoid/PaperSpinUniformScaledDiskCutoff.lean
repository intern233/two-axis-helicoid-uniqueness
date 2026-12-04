import TwoAxisHelicoid.PaperSpinLocalPlaneTranslations
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold

def spinUnitDiskBump : ContDiffBump (0:ℂ):=⟨1/2,1,by norm_num,by norm_num⟩
def spinScaledDiskCutoff (r:ℝ) (x:ℂ):ℝ:=spinUnitDiskBump (r⁻¹ • x)

theorem spinScaledDiskCutoff_smooth (r:ℝ):ContDiff ℝ ∞ (spinScaledDiskCutoff r):=
  spinUnitDiskBump.contDiff.comp ((r⁻¹ • ContinuousLinearMap.id ℝ ℂ).contDiff)

theorem spinScaledDiskCutoff_interval (r:ℝ) (x:ℂ):0≤spinScaledDiskCutoff r x ∧ spinScaledDiskCutoff r x≤1:=
  ⟨spinUnitDiskBump.nonneg,spinUnitDiskBump.le_one⟩

theorem spinScaledDiskCutoff_one {r:ℝ} (rp:0<r) {x:ℂ} (small:‖x‖≤r/2):spinScaledDiskCutoff r x=1:=by
  apply spinUnitDiskBump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
  change r⁻¹*‖x‖≤1/2
  rw [←div_eq_inv_mul,div_le_iff₀ rp]
  linarith

theorem spinScaledDiskCutoff_zero {r:ℝ} (rp:0<r) {x:ℂ} (large:r≤‖x‖):spinScaledDiskCutoff r x=0:=by
  apply spinUnitDiskBump.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
  change 1≤r⁻¹*‖x‖
  rwa [←div_eq_inv_mul,one_le_div rp]

theorem spinScaledDiskCutoff_derivative_bound:
    ∃ C:ℝ,0<C ∧ ∀r:ℝ,0<r→∀x,‖fderiv ℝ (spinScaledDiskCutoff r) x‖≤C/r:=by
  let b:=spinUnitDiskBump
  have sm:ContDiff ℝ ∞ (b:ℂ→ℝ):=b.contDiff
  obtain ⟨D,bd⟩:=b.hasCompactSupport.fderiv (𝕜:=ℝ) |>.exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  refine ⟨max D 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro r rp x
  let T:ℂ→L[ℝ]ℂ:=r⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have der: fderiv ℝ (spinScaledDiskCutoff r) x=(fderiv ℝ (b:ℂ→ℝ) (T x)).comp T:=
    (((sm.differentiable (by simp) (T x)).hasFDerivAt).comp x (T.hasFDerivAt)).fderiv
  rw [der]
  calc _≤‖fderiv ℝ (b:ℂ→ℝ) (T x)‖*‖T‖:=ContinuousLinearMap.opNorm_comp_le _ _
       _≤(max D 1)*‖T‖:=mul_le_mul_of_nonneg_right ((bd _).trans (le_max_left _ _)) (norm_nonneg _)
       _=max D 1/r:=by simp [T,norm_smul,rp.le,div_eq_mul_inv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinScaledDiskCutoff_derivative_bound
