import TwoAxisHelicoid.PaperEverySufficientlySmallSeparatingPunctureBoundaryDetectsBothSidesOfTheMeanOfAnyHolomorphicPhysicalPrimitive
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Real
open scoped Topology

private theorem normalized_real_part_vanishes
    {ι:Type*}{l:Filter ι}{R:ℝ}(pR:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (a:ι→ℝ)(pos:∀i,0≤a i)(van:Tendsto a l (𝓝 0))
    (osc:∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),∀w∈frontier (U i),a i*‖F z-F w‖<ε):
    ∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),|a i*(F z).re|<ε:=by
  obtain ⟨m,one⟩:=every_sufficiently_small_enclosing_material_boundary_meets_a_fixed_lower_halfplane_for_a_single_valued_holomorphic_primitive pR F an U op owns sh
  obtain ⟨n,two⟩:=every_sufficiently_small_enclosing_material_boundary_meets_a_fixed_lower_halfplane_for_a_single_valued_holomorphic_primitive pR (fun z=>-F z) an.neg U op owns sh
  intro ε ep
  have sm(c:ℝ):∀ᶠ i in l,a i*c<ε/2:=by
    exact ((van.mul_const c).congr' (by rfl) |>.eventually_lt_const (by simpa using half_pos ep))
  filter_upwards [one (m+1) (by linarith),two (n+1) (by linarith),sm (m+1),sm (n+1),
    osc (ε/2) (half_pos ep)] with i front back lo hi diff
  obtain ⟨u,hu,ub⟩:=front
  obtain ⟨v,hv,vb⟩:=back
  rw [Complex.neg_re] at vb
  intro z hz
  have upper:=mul_le_mul_of_nonneg_left ((F z-F u).re_le_norm) (pos i)
  have lower:=mul_le_mul_of_nonneg_left ((F v-F z).re_le_norm) (pos i)
  rw [Complex.sub_re,mul_sub] at upper lower
  rw [abs_lt]
  constructor
  · linarith [diff v hv z hz,mul_le_mul_of_nonneg_left vb (pos i),mul_neg (a i) (F v).re]
  · linarith [diff z hz u hu,mul_le_mul_of_nonneg_left ub (pos i)]

/-- A sublinear oscillation estimate on essential physical end loops controls
the additive constants of the primitive on those loops as well. -/
theorem small_scaled_oscillation_of_a_single_valued_holomorphic_primitive_on_shrinking_separating_boundaries_forces_uniform_scaled_vanishing
    {ι:Type*}{l:Filter ι}{R:ℝ}(pR:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (a:ι→ℝ)(pos:∀i,0≤a i)(van:Tendsto a l (𝓝 0))
    (osc:∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),∀w∈frontier (U i),a i*‖F z-F w‖<ε):
    ∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),a i*‖F z‖<ε:=by
  let J:=fun z=>-Complex.I*F z
  have aj:AnalyticOnNhd ℂ J {z:ℂ|0<‖z‖ ∧ ‖z‖<R}:=analyticOnNhd_const.mul an
  have oj:∀ε>0,∀ᶠ i in l,∀z∈frontier (U i),∀w∈frontier (U i),a i*‖J z-J w‖<ε:=by
    intro ε ep
    filter_upwards [osc ε ep] with i h z hz w hw
    simpa only [J,←mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul] using h z hz w hw
  intro ε ep
  filter_upwards [normalized_real_part_vanishes pR F an U op owns sh a pos van osc (ε/2) (half_pos ep),
    normalized_real_part_vanishes pR J aj U op owns sh a pos van oj (ε/2) (half_pos ep)] with i re im z hz
  have x:=re z hz
  have y:=im z hz
  simp [J,Complex.mul_re] at y
  rw [←abs_mul] at y
  have bound:=mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (F z)) (pos i)
  rw [mul_add,←abs_of_nonneg (pos i),←abs_mul,←abs_mul] at bound
  rw [abs_of_nonneg (pos i)] at bound
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_scaled_oscillation_of_a_single_valued_holomorphic_primitive_on_shrinking_separating_boundaries_forces_uniform_scaled_vanishing
