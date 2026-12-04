import TwoAxisHelicoid.PaperFiniteModulusArcHeightBarrier
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric 
open scoped Topology RealInnerProductSpace

/-- Every point of a positive-radius boundary circle sees physical
directions outside any prescribed open hemisphere. Properness is
used for the actual physical position, not for a harmonic conjugate. -/
theorem finite_modulus_every_point_has_both_physical_sides {r R:ℝ} (rp:0<r) (rR:r<R)
    (X:ℂ→E3) (escape:∀B:ℝ,∃t:ℝ,r<t ∧ ∀z:ℂ,r<‖z‖→‖z‖<t→B<‖X z‖)
    (n:E3) (W:ℂ→ℂ) (realPart:∀z:ℂ,(W z).re=inner ℝ (X z) n)
    (hol:∀z:ℂ,r<‖z‖→‖z‖<R→DifferentiableAt ℂ W z) {u:ℂ} (hu:‖u‖=r) :
    ∃z:ℕ→ℂ,∃v:E3,‖v‖=1 ∧ inner ℝ v n≤0 ∧
      (∀i,r<‖z i‖ ∧ ‖z i‖<R) ∧ Tendsto z atTop (𝓝 u) ∧
      Tendsto (fun i=>‖X (z i)‖) atTop atTop ∧
      Tendsto (fun i=>‖X (z i)‖⁻¹ • X (z i)) atTop (𝓝 v) := by
  classical
  have find {V:Set ℂ} (nv:V∈𝓝 u) {d c:ℝ} (rd:r<d) (cp:0<c) :
      ∃z∈V,r<‖z‖ ∧ ‖z‖<d ∧ inner ℝ (X z) n≤c*‖X z‖ := by
    by_contra! none
    apply finite_modulus_local_arc_cannot_escape_in_height rp rR hol hu nv
    intro B
    obtain ⟨t,rt,far⟩:=escape (B/c)
    refine ⟨min t d,lt_min rt rd,?_⟩
    intro z zv rz zt
    rw [realPart]
    exact ((div_lt_iff₀ cp).mp (far z rz (lt_min_iff.mp zt).1)).trans (by
      simpa only [mul_comm] using none z zv rz (lt_min_iff.mp zt).2)
  let a (i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ap (i:ℕ):0<a i:=by dsimp [a];positivity
  have ac:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have step (i:ℕ) : ∃z∈ball u (a i),r<‖z‖ ∧ ‖z‖<R ∧ (i:ℝ)+1<‖X z‖ ∧
      inner ℝ (X z) n≤a i*‖X z‖ := by
    obtain ⟨t,rt,h⟩:=escape ((i:ℝ)+1)
    obtain ⟨z,inBall,lo,hi,side⟩:=find (ball_mem_nhds u (ap i)) (lt_min rt rR) (ap i)
    exact ⟨z,inBall,lo,(lt_min_iff.mp hi).2,h z lo (lt_min_iff.mp hi).1,side⟩
  choose z ballZ lo hi normZ height using step
  have zlim:Tendsto z atTop (𝓝 u):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun i=>dist_nonneg) (fun i=>(mem_ball.mp (ballZ i)).le) ac)
  have normLim:Tendsto (fun i=>‖X (z i)‖) atTop atTop:=
    tendsto_atTop_mono (fun i=>by linarith [normZ i]) tendsto_natCast_atTop_atTop
  let D (i:ℕ):=‖X (z i)‖⁻¹ • X (z i)
  have pos (i:ℕ):0<‖X (z i)‖:=by linarith [normZ i,Nat.cast_nonneg (α:=ℝ) i]
  have bd (i:ℕ):D i∈sphere (0:E3) 1:=by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖X (z i)‖⁻¹ • X (z i)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos i)),inv_mul_cancel₀ (pos i).ne']
  obtain ⟨v,hv,φ,mon,cv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq bd
  refine ⟨z ∘ φ,v,mem_sphere_zero_iff_norm.mp hv,?_,fun i=>⟨lo _,hi _⟩,
    zlim.comp mon.tendsto_atTop,normLim.comp mon.tendsto_atTop,cv⟩
  apply le_of_tendsto_of_tendsto (cv.inner tendsto_const_nhds) (ac.comp mon.tendsto_atTop)
  exact .of_forall (fun i=>by
    change inner ℝ (‖X (z (φ i))‖⁻¹ • X (z (φ i))) n≤a (φ i)
    rw [real_inner_smul_left,←div_eq_inv_mul,div_le_iff₀ (pos _)]
    exact height _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_modulus_every_point_has_both_physical_sides

