import TwoAxisHelicoid.PaperRawDoubleEndTouchingDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Tangential annihilation on unit vectors controls the operator norm
on the whole horizontal parameter disk after composition. -/
theorem unit_range_annihilation_controls_composition (D : E3 →L[ℝ] ℝ) (T : ℂ →L[ℝ] E3)
    {ε : ℝ} (ep : 0≤ε) (bd : ∀ w∈Set.range T, ‖w‖=1 → |D w|≤ε) :
    ‖D.comp T‖ ≤ ε*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ep (norm_nonneg _))
  intro v
  by_cases zero : T v=0
  · simp only [ContinuousLinearMap.comp_apply,zero,map_zero,norm_zero];positivity
  have vp : 0<‖T v‖ := norm_pos_iff.mpr zero
  let w:=‖T v‖⁻¹ • T v
  have u : ‖w‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  have b := bd w ⟨‖T v‖⁻¹ • v,map_smul _ _ _⟩ u
  change |D (‖T v‖⁻¹ • T v)|≤ε at b
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr vp),←div_eq_inv_mul] at b
  have r := (div_le_iff₀ vp).mp b
  exact r.trans ((mul_le_mul_of_nonneg_left (T.le_opNorm v) ep).trans_eq (mul_assoc _ _ _).symm)

/-- The derivative of the true signed gap tends to zero along a disk
whose bounded tangent maps approach the kernel of the plaque covector. -/
theorem disk_gap_derivative_tends_to_zero
    {V : Set ℂ} (op : IsOpen V) (J : ℂ → E3) (G : E3 → ℝ) {o : E3}
    {z : ℕ → ℂ} (inside : ∀ n,z n ∈V) (spatial : Tendsto (J ∘ z) atTop (𝓝 o))
    (sg : ContDiffAt ℝ 2 G o) (sj : ∀ w∈V,DifferentiableAt ℝ J w)
    {C : ℝ≥0} (lip : LipschitzOnWith C J V)
    (unit : ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ w∈range (fderiv ℝ J (z n)),‖w‖=1 → |fderiv ℝ G o w|<ε) :
    Tendsto (fun n=>‖fderiv ℝ (G ∘ J) (z n)‖) atTop (𝓝 0) := by
  let D := fderiv ℝ G o
  let T (n:ℕ) := fderiv ℝ J (z n)
  have bound (n:ℕ) : ‖T n‖≤(C:ℝ) := norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds (inside n)) lip
  have gap : Tendsto (fun n=>‖fderiv ℝ G (J (z n))-D‖) atTop (𝓝 0) := by
    have cv: Tendsto (fun n=> fderiv ℝ G (J (z n))) atTop (𝓝 D) :=
      ((sg.fderiv_right (m:=1) (by norm_num)).continuousAt.tendsto.comp spatial)
    simpa only [sub_self,norm_zero] using (cv.sub (tendsto_const_nhds (x:=D))).norm
  apply Metric.tendsto_atTop.mpr
  intro e hp
  let t:=e/(4*((C:ℝ)+1))
  have tp : 0<t := by dsimp [t];positivity
  have times : t*(4*((C:ℝ)+1))=e := div_mul_cancel₀ _ (by positivity)
  apply eventually_atTop.mp
  filter_upwards [unit t tp,gap.eventually (gt_mem_nhds tp),spatial.eventually (sg.eventually (by norm_num))] with n un gd sm
  have n1:=unit_range_annihilation_controls_composition D (T n) tp.le (fun w hw one=>(un w hw one).le)
  have n2: ‖(fderiv ℝ G (J (z n))-D).comp (T n)‖ ≤ t*(C:ℝ) :=
    ((fderiv ℝ G (J (z n))-D).opNorm_comp_le _).trans (mul_le_mul gd.le (bound n) (norm_nonneg _) tp.le)
  have eq : fderiv ℝ (G ∘ J) (z n) = (fderiv ℝ G (J (z n))-D).comp (T n)+D.comp (T n) := by
    rw [fderiv_comp (z n) (f:=J) (g:=G) (sm.differentiableAt two_ne_zero) (sj _ (inside n))]
    ext w
    simp [T]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),eq]
  have n3:=n1.trans (mul_le_mul_of_nonneg_left (bound n) tp.le)
  have sum:= (norm_add_le _ _).trans (add_le_add n2 n3)
  exact sum.trans_lt (by nlinarith [mul_nonneg tp.le C.2])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disk_gap_derivative_tends_to_zero
