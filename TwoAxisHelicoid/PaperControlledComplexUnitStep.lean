import TwoAxisHelicoid.PaperContinuousRadialSheetStep

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Continuous continuation in an arbitrary complex logarithmic
direction, jointly in the direction and the initial sheet point. -/
theorem controlled_joint_complex_sheet_step {M:Type*}[TopologicalSpace M][T2Space M]
    (P:M→ℂ)(h:M→ℝ)(cp:Continuous P)(ch:Continuous h)
    {δ η lam:ℝ}(lp:0 < lam)(dp:0 < δ)(_ep:0 < η)
    (loc:IsLocalHomeomorphOn P {v:M|h v < δ*‖P v‖})
    (disks:∀y:M,h y < η*‖P y‖ → ∃F:C(closedBall (0:ℂ) 1,M),F ⟨0,by simp⟩=y ∧
      ∀z,P (F z)=Complex.exp z*P y ∧ h (F z)≤lam*h y):
    let θ:=min η (δ*Real.exp (-1)/lam)
    let V:={v:M|h v < θ*‖P v‖}
      ∃F:C(closedBall (0:ℂ) 1×V,M),(∀v:V,F (⟨0,by simp⟩,v)=v) ∧
        ∀(z:closedBall (0:ℂ) 1)(v:V),P (F (z,v))=Complex.exp z*P v ∧ h (F (z,v))≤lam*h v:=by
  let θ:=min η (δ*Real.exp (-1)/lam)
  let V:={v:M|h v < θ*‖P v‖}
  let U:={v:M|h v < δ*‖P v‖}
  let B:=closedBall (0:ℂ) 1
  let j(t:unitInterval)(z:B):B:=⟨t.val • z.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    exact (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)).trans (by simpa only [one_mul] using mem_closedBall_zero_iff.mp z.2)⟩
  have cj(z:B):Continuous (fun t:unitInterval=>j t z):=(continuous_subtype_val.smul continuous_const).subtype_mk _
  have get(v:V):∃f:C(B,M),f ⟨0,by exact mem_closedBall_self zero_le_one⟩=v ∧
      ∀z,P (f z)=Complex.exp (z:ℂ)*P v ∧ h (f z)≤lam*h v:=by
    exact disks v ((show h v < θ*‖P v‖ from v.2).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  choose f start spec using get
  have pj(t:unitInterval)(z:B):Real.exp (-1)≤‖Complex.exp (j t z)‖:=by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have n:=mem_closedBall_zero_iff.mp (j t z).2
    linarith [abs_re_le_norm ((j t z):ℂ),neg_abs_le ((j t z):ℂ).re]
  have inside(t:unitInterval)(z:B)(v:V):f v (j t z)∈U:=by
    have small: h v < (δ*Real.exp (-1)/lam)*‖P v‖:=(show h v < θ*‖P v‖ from v.2).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    change h (f v (j t z)) < δ*‖P (f v (j t z))‖
    rw [(spec v _).1,norm_mul]
    apply ((spec v _).2.trans_lt (show lam*h v < δ*(Real.exp (-1)*‖P v‖) by
      have d:=mul_lt_mul_of_pos_left small lp
      have id:lam*(δ*Real.exp (-1)/lam)=δ*Real.exp (-1):=by field_simp
      simpa only [←mul_assoc,id] using d)).trans_le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pj t z) (norm_nonneg _)) dp.le
  let G:unitInterval×(B×V)→U:=fun p=>⟨f p.2.2 (j p.1 p.2.1),inside _ _ _⟩
  let base:C(unitInterval×(B×V),ℂ):=⟨fun p=>Complex.exp ((p.1:ℝ) • (p.2.1:ℂ))*P p.2.2,by
    exact (Complex.continuous_exp.comp ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).mul
      (cp.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
  have op:IsOpen U:=isOpen_lt ch (continuous_const.mul cp.norm)
  have cg:Continuous G:=(local_homeomorph_on_open_domain op loc).continuous_lift (T2Space.isSeparatedMap _)
    base (funext fun p=>(spec _ _).1) (continuous_induced_rng.mpr (by
      change Continuous (fun p:B×V=>f p.2 (j 0 p.1))
      have j0(z:B):j 0 z=⟨0,by exact mem_closedBall_self zero_le_one⟩:=Subtype.ext (zero_smul ℝ _)
      simp_rw [j0,start]
      exact continuous_subtype_val.comp continuous_snd))
    (fun p=>((f p.2).continuous.comp (cj p.1)).subtype_mk _)
  have j1(z:B):j 1 z=z:=Subtype.ext (one_smul ℝ _)
  let F:C(B×V,M):=⟨fun p=>f p.2 p.1,by
    have con:=continuous_subtype_val.comp (cg.comp (Continuous.prodMk_right 1))
    change Continuous (fun p:B×V=>f p.2 (j 1 p.1)) at con
    simpa only [j1] using con⟩
  exact ⟨F,start,fun z v=>spec v z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.controlled_joint_complex_sheet_step
