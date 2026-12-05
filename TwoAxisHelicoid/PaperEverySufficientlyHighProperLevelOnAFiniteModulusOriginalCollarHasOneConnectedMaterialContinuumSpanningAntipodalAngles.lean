import TwoAxisHelicoid.PaperAContinuousRectangleHeightWithOppositeRadialSideSignsHasAWholeLevelContinuumSpanningBothAngularEdges
import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology unitInterval Manifold ContDiff

/-- On a positive-radius end collar every high level of any proper
exhaustion contains a single compact connected continuum reaching opposite
material rays. The result includes critical levels and can be localized
arbitrarily far into the collar. -/
theorem on_a_finite_modulus_collar_each_high_proper_level_has_one_connected_continuum_meeting_opposite_material_rays
    {M:Type*}[TopologicalSpace M] (d:OpenPartialHomeomorph M ℂ) {r R:ℝ}
    (rp:0<r) (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (h:M→ℝ)(ch:Continuous h)(proper:∀v:ℝ,IsCompact {q:M|h q≤v})
    {t:ℝ}(rt:r<t)(tr:t<R) :
    ∃B:ℝ,∀H:ℝ,B≤H → ∃K:Set M,IsCompact K ∧ IsConnected K ∧
      (∀q∈K,h q=H ∧ q∈d.source ∧ r<‖d q‖ ∧ ‖d q‖≤t) ∧
      (∃p∈K,r<(d p).re) ∧ ∃q∈K,(d q).re < -r := by
  let arg := fun v:unitInterval=>Complex.exp (((Real.pi*(v:ℝ):ℝ):ℂ)*Complex.I)
  have carg : Continuous arg := by dsimp [arg];fun_prop
  have normarg (v:unitInterval) : ‖arg v‖=1 := by simp [arg,Complex.norm_exp]
  have arg0 : arg 0=1 := by simp [arg]
  have arg1 : arg 1= -1 := by simp [arg,Complex.exp_pi_mul_I]
  let rim := fun v:unitInterval=>(t:ℂ)*arg v
  have trim (v:unitInterval) : rim v∈d.target := by
    rw [target]
    simpa [rim,norm_mul,normarg,Real.norm_eq_abs,abs_of_pos (rp.trans rt)] using And.intro rt tr
  have cr : Continuous rim := continuous_const.mul carg
  have chr : Continuous (h ∘ d.symm ∘ rim) := ch.comp (d.continuousOn_invFun.comp_continuous cr trim)
  obtain ⟨v,_,maxv⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α:=unitInterval)) chr.continuousOn
  refine ⟨h (d.symm (rim v)),?_⟩
  intro H high
  obtain ⟨t',rt',arr⟩:=cofinal _ (proper H)
  let b := (r+min t t')/2
  have lo : r<b := by dsimp [b];linarith [lt_min rt rt']
  have bt : b<t := by dsimp [b];linarith [min_le_left t t',rt]
  have bt' : b<t' := by dsimp [b];linarith [min_le_right t t',rt']
  let rad := fun u:unitInterval=>b+(1-(u:ℝ))*(t-b)
  have cc : Continuous rad := by dsimp [rad];fun_prop
  have rb (u:unitInterval) : b ≤ rad u ∧ rad u ≤ t := by
    dsimp [rad]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr bt.le)]
    · nlinarith only [mul_nonneg u.property.1 (sub_nonneg.mpr bt.le)]
  let Z := fun q:unitInterval × unitInterval=>(rad q.1:ℂ)*arg q.2
  have cz : Continuous Z := (Complex.continuous_ofReal.comp (cc.comp continuous_fst)).mul (carg.comp continuous_snd)
  have normZ (q:unitInterval × unitInterval) : ‖Z q‖=rad q.1 := by
    simp [Z,normarg,Real.norm_eq_abs,abs_of_pos ((rp.trans lo).trans_le (rb _).1)]
  have all (q:unitInterval × unitInterval) : Z q∈d.target := by
    rw [target];exact ⟨normZ q ▸ lo.trans_le (rb _).1,normZ q ▸ (rb _).2.trans_lt tr⟩
  let X := d.symm ∘ Z
  have cx : Continuous X := d.continuousOn_invFun.comp_continuous cz all
  have rad0 : rad 0=t := by simp [rad]
  have rad1 : rad 1=b := by simp [rad]
  obtain ⟨D,dk,dc,level,⟨u,ud,u0⟩,w,wd,w1⟩ :=
    a_single_compact_connected_level_set_crosses_both_angular_edges_of_a_rectangle
      (fun q=>h (X q)-H) ((ch.comp cx).sub continuous_const) (by
        intro y
        have eq : X (0,y)=d.symm (rim y) := by change d.symm ((rad 0:ℂ)*arg y)=_;rw [rad0]
        exact sub_nonpos.mpr (eq ▸ (maxv (mem_univ y)).trans high)) (by
        intro y
        have eq : ‖Z (1,y)‖=b := (normZ _).trans rad1
        exact sub_nonneg.mpr (le_of_not_ge (arr _ (eq ▸ lo) (eq ▸ bt'))))
  refine ⟨X '' D,dk.image cx,dc.image _ cx.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨q,qd,rfl⟩
    have eq : d (X q)=Z q := d.right_inv (all q)
    rw [eq,normZ]
    exact ⟨sub_eq_zero.mp (level q qd),d.map_target (all q),lo.trans_le (rb _).1,(rb _).2⟩
  · refine ⟨X u,⟨u,ud,rfl⟩,?_⟩
    rw [show d (X u)=Z u from d.right_inv (all u)]
    change r<((rad u.1:ℂ)*arg u.2).re
    rw [u0,arg0,mul_one,Complex.ofReal_re]
    exact lo.trans_le (rb _).1
  · refine ⟨X w,⟨w,wd,rfl⟩,?_⟩
    rw [show d (X w)=Z w from d.right_inv (all w)]
    change ((rad w.1:ℂ)*arg w.2).re < -r
    rw [w1,arg1,mul_neg,mul_one,Complex.neg_re,Complex.ofReal_re]
    exact neg_lt_neg (lo.trans_le (rb _).1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_finite_modulus_collar_each_high_proper_level_has_one_connected_continuum_meeting_opposite_material_rays
