import TwoAxisHelicoid.PaperLocalizedScalarEndSamples
import TwoAxisHelicoid.PaperLocalAnnularPhysicalDirections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology
/-- At each individual ideal point of a finite-modulus collar, every
holomorphic scalar can be sampled so its norm is sublinear relative to
the true escaping physical radius. The points may approach tangentially. -/
theorem finite_modulus_pointwise_sublinear_scalar {r R:ℝ} (rp:0<r) (rR:r<R)
    (X:ℂ→E3) (escape:∀B:ℝ,∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→‖z‖<t→B<‖X z‖)
    (W:ℂ→ℂ) (hol:∀z:ℂ,r<‖z‖→‖z‖<R→DifferentiableAt ℂ W z) {u:ℂ} (hu:‖u‖=r) :
    ∃z:ℕ→ℂ,∃v:E3,‖v‖=1 ∧ (∀i,r<‖z i‖ ∧ ‖z i‖<R) ∧ Tendsto z atTop (𝓝 u) ∧
      Tendsto (fun i=>‖X (z i)‖) atTop atTop ∧
      Tendsto (fun i=>‖W (z i)‖ / ‖X (z i)‖) atTop (𝓝 0) ∧
      Tendsto (fun i=>‖X (z i)‖⁻¹ • X (z i)) atTop (𝓝 v) := by
  classical
  let a (i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ap (i:ℕ):0<a i:=by dsimp [a];positivity
  have ac:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have step (i:ℕ):∃z∈ball u (a i),r<‖z‖ ∧ ‖z‖<R ∧ (i:ℝ)+1<‖X z‖ ∧ ‖W z‖/‖X z‖≤a i:=by
    obtain ⟨B,bd⟩:=bounded_holomorphic_samples_on_every_annular_arc rp rR hol hu (ball_mem_nhds u (ap i))
    obtain ⟨t,rt,far⟩:=escape (max ((i:ℝ)+1) (B/a i))
    obtain ⟨z,close,rz,zt,small⟩:=bd (min t R) (lt_min rt rR)
    have big:=far z rz (lt_min_iff.mp zt).1
    have large: (i:ℝ)+1<‖X z‖:=(le_max_left _ _).trans_lt big
    have pos:0<‖X z‖:=by linarith [Nat.cast_nonneg (α:=ℝ) i]
    refine ⟨z,close,rz,(lt_min_iff.mp zt).2,large,(div_le_iff₀ pos).mpr ?_⟩
    exact small.trans (by simpa only [mul_comm] using ((div_lt_iff₀ (ap i)).mp ((le_max_right _ _).trans_lt big)).le)
  choose z close lo hi rad frac using step
  have zlim:Tendsto z atTop (𝓝 u):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(mem_ball.mp (close i)).le) ac)
  have huge:Tendsto (fun i=>‖X (z i)‖) atTop atTop:=tendsto_atTop_mono (fun i=>by linarith [rad i]) tendsto_natCast_atTop_atTop
  have sublinear:Tendsto (fun i=>‖W (z i)‖/‖X (z i)‖) atTop (𝓝 0):=
    squeeze_zero (fun _=>div_nonneg (norm_nonneg _) (norm_nonneg _)) frac ac
  let D(i:ℕ):=‖X (z i)‖⁻¹ • X (z i)
  have bd(i:ℕ):D i∈sphere (0:E3) 1:=by
    have pos:0<‖X (z i)‖:=by linarith [rad i,Nat.cast_nonneg (α:=ℝ) i]
    rw [mem_sphere_zero_iff_norm]
    change ‖‖X (z i)‖⁻¹ • X (z i)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  obtain ⟨v,vb,φ,mon,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq bd
  exact ⟨z ∘ φ,v,mem_sphere_zero_iff_norm.mp vb,fun i=>⟨lo _,hi _⟩,
    zlim.comp mon.tendsto_atTop,huge.comp mon.tendsto_atTop,sublinear.comp mon.tendsto_atTop,cv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_modulus_pointwise_sublinear_scalar

