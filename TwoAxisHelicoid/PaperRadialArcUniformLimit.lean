import TwoAxisHelicoid.PaperLipschitzSameFilterCompactness
import TwoAxisHelicoid.PaperIntrinsicRadialCauchy
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology NNReal unitInterval

/-- A family of bounded radial-length arcs, with physical anchors in
one compact set not meeting zero, converges uniformly along the
prescribed ultrafilter. Every point of the limiting arc
remains at a nonzero Euclidean distance from the origin. -/
theorem radial_lipschitz_arcs_have_nonvanishing_uniform_ultralimit
    {ι:Type*} (l:Ultrafilter ι) (γ:ι→unitInterval→E3) {C:Set E3}
    (cc:IsCompact C) (cn:C.Nonempty) (cnz:∀ v∈C,v≠0) (anchor:∀ i,γ i 0∈C)
    (nz:∀ i t,γ i t≠0) {L:ℝ≥0}
    (radii:∀ i,LipschitzWith L (fun t=>Real.log ‖γ i t‖))
    (directions:∀ i,LipschitzWith L (fun t=>(1/2:ℝ) • (‖γ i t‖⁻¹ • γ i t))) :
    ∃ f:C(unitInterval,E3),TendstoUniformly γ f (l:Filter ι) ∧ ∀ t,f t≠0 := by
  let rad:=fun v:E3=>(Real.log ‖v‖,(1/2:ℝ) • (‖v‖⁻¹ • v))
  let undo:C(ℝ×E3,E3):=⟨fun v=>Real.exp v.1 • ((2:ℝ) • v.2), (Real.continuous_exp.comp continuous_fst).smul (continuous_snd.const_smul (2:ℝ))⟩
  have same (v:E3) (vn:v≠0):undo (rad v)=v:=by
    change Real.exp (Real.log ‖v‖) • ((2:ℝ) • ((1/2:ℝ) • (‖v‖⁻¹ • v)))=v
    rw [Real.exp_log (norm_pos_iff.mpr vn),smul_smul (2:ℝ) (1/2:ℝ),show (2:ℝ)*(1/2)=1 by norm_num,
      one_smul,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr vn),one_smul]
  have cp:ContinuousOn (fun v:E3=>‖Real.log ‖v‖‖) C:=(continuous_norm.continuousOn.log (fun x hx=>norm_ne_zero_iff.mpr (cnz _ hx))).norm
  obtain ⟨v,_,vb⟩:=cc.exists_isMaxOn cn cp
  have lip (i:ι):LipschitzWith L (fun t=>rad (γ i t)):=by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact max_le ((radii i).dist_le_mul s t) ((directions i).dist_le_mul s t)
  have angNorm (i:ι) (t:unitInterval):‖(rad (γ i t)).2‖=1/2:=by
    change ‖(1/2:ℝ) • (‖γ i t‖⁻¹ • γ i t)‖=1/2
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz _ _)),mul_one]
  have bound(i:ι)(t:unitInterval):‖rad (γ i t)‖≤max (‖Real.log ‖v‖‖+(L:ℝ)) (1/2):=by
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      have len:= (radii i).dist_le_mul t 0
      have init:‖Real.log ‖γ i 0‖‖≤‖Real.log ‖v‖‖:=vb (anchor i)
      have diam:dist t 0≤1:=by change |(t:ℝ)-0|≤1;simpa only [sub_zero,abs_of_nonneg t.2.1] using t.2.2
      have near:=len.trans (mul_le_mul_of_nonneg_left diam L.2)
      have triangle:=norm_le_insert (Real.log ‖γ i 0‖) (Real.log ‖γ i t‖)
      rw [norm_sub_rev (Real.log ‖γ i 0‖)] at triangle
      change ‖Real.log ‖γ i t‖‖≤_
      rw [Real.dist_eq] at near
      linarith only [triangle,init,near,Real.norm_eq_abs (Real.log ‖γ i t‖-Real.log ‖γ i 0‖)]
    · rw [angNorm];exact le_max_right _ _
  obtain ⟨g,uniform,_⟩:=bounded_lipschitz_uniform_ultralimit l _ lip bound
  let b:ι→C(unitInterval,ℝ×E3):=fun i=>⟨fun t=>rad (γ i t),(lip i).continuous⟩
  have bg:Tendsto b (l:Filter ι) (𝓝 g):=ContinuousMap.tendsto_iff_tendstoUniformly.mpr uniform
  have back:=ContinuousMap.tendsto_iff_tendstoUniformly.mp
    ((ContinuousMap.continuous_postcomp (X:=unitInterval) undo).continuousAt.tendsto.comp bg)
  have normg(t:unitInterval):‖(g t).2‖=1/2:=
    tendsto_nhds_unique ((continuous_snd.continuousAt.tendsto.comp (uniform.tendsto_at t)).norm)
      (tendsto_const_nhds.congr (fun i=>(angNorm i t).symm))
  refine ⟨undo.comp g,?_,?_⟩
  · exact (tendstoUniformly_congr (Eventually.of_forall (fun i=>funext (fun t=>same (γ i t) (nz i t))))).mp back
  · intro t
    apply smul_ne_zero (Real.exp_pos _).ne'
    apply smul_ne_zero (by norm_num)
    exact norm_ne_zero_iff.mp (by rw [normg];norm_num)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_lipschitz_arcs_have_nonvanishing_uniform_ultralimit
