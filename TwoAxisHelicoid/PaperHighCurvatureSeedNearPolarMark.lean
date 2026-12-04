import TwoAxisHelicoid.PaperRawPolarMarksCurvatureDoubling
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- At the selected conical contacts, the doubling estimate holds at every
fixed fraction of the marked curvature length. Consequently, at that
length scale a spatially and intrinsically arbitrarily close point may
have arbitrarily larger curvature. -/
theorem curvature_seed_of_all_scale_doubling {M:Type*}[TopologicalSpace M](Z:M→E3)(K:M→ℝ)(p:ℕ→M)
    (pos:∀i,0<K (p i))
    (fine:Tendsto (fun i=>(K (p i))⁻¹/‖Z (p i)‖) atTop (𝓝 0))
    (doubling:∀d:ℕ→ℝ,(∀i,0<d i) → Tendsto (fun i=>d i/‖Z (p i)‖) atTop (𝓝 0) →
        ∀ε:ℝ,0<ε → ∀ᶠ i in atTop, ε≤d i*K (p i) →
          ∃z:M,HasShortPhysicalPath Z (p i) z (d i*(1/32)) ∧ 2<d i*K z)
    {H:ℝ}(hp:0<H):
    ∀ᶠ i in atTop,∃z:M,2*H^2*K (p i)<K z ∧
      HasShortPhysicalPath Z (p i) z ((K (p i))⁻¹/(32*H^2)):=by
  let a:ℝ:=(H^2)⁻¹
  have ap:0<a:=inv_pos.mpr (sq_pos_of_pos hp)
  let d(i:ℕ):ℝ:=a*(K (p i))⁻¹
  have ds:Tendsto (fun i=>d i/‖Z (p i)‖) atTop (𝓝 0):=by
    simpa only [d,mul_div_assoc,mul_zero] using (tendsto_const_nhds (x:=a)).mul fine
  filter_upwards [doubling d (fun i=>mul_pos ap (inv_pos.mpr (pos i))) ds a ap] with i choose
  obtain ⟨z,near,high⟩:=choose (by dsimp [d];rw [mul_assoc,inv_mul_cancel₀ (pos i).ne',mul_one])
  refine ⟨z,?_,?_⟩
  · change 2<(H^2)⁻¹*(K (p i))⁻¹*K z at high
    have eq:(H^2)⁻¹*(K (p i))⁻¹*K z=K z/(H^2*K (p i)):=by field_simp [hp.ne',(pos i).ne']
    rw [eq,lt_div_iff₀ (mul_pos (sq_pos_of_pos hp) (pos i))] at high
    linarith
  · have eq:d i*(1/32)=(K (p i))⁻¹/(32*H^2):=by dsimp [d,a];field_simp [hp.ne',(pos i).ne']
    exact eq ▸ near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_seed_of_all_scale_doubling
