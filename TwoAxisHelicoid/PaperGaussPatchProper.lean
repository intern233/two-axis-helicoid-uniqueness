import TwoAxisHelicoid.PaperHalfplaneBoundaryDecay
import TwoAxisHelicoid.PaperProperBoundaryHeight

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- Properness of a conformal coordinate on a closed half-plane from
omission of a disk and the physical boundary heights. -/
theorem gauss_patch_coordinate_proper {P : ℂ→ℂ}
    (hp : DiffContOnCl ℂ P {z : ℂ | 0<z.re}) {a : ℂ} {d : ℝ}
    (dp : 0<d) (away : ∀ z : ℂ, 0≤z.re → d≤‖P z-a‖)
    (edge : ∀ L : ℝ, ∃ T : ℝ,∀ t : ℝ,T≤|t| → L≤‖P (t*I)‖) :
    ∀ L : ℝ, ∃ R : ℝ, ∀ z : ℂ,0≤z.re → R≤‖z‖ → L≤‖P z‖ := by
  let f (z : ℂ) := (P z-a)⁻¹
  have onClosed : closure {z : ℂ | 0<z.re} ⊆ {z : ℂ | 0≤z.re} :=
    closure_minimal (fun z hz=>(show 0<z.re from hz).le) (isClosed_le continuous_const continuous_re)
  have nz {z : ℂ} (h : 0≤z.re) : P z-a≠0 := norm_pos_iff.mp (dp.trans_le (away z h))
  have hd : DiffContOnCl ℂ f {z : ℂ | 0<z.re} := by
    refine ⟨fun z hz => ((hp.differentiableOn z hz).sub_const a).inv (nz hz.le),?_⟩
    exact (hp.continuousOn.sub continuousOn_const).inv₀ (fun z hz => nz (onClosed hz))
  have bd (z : ℂ) (h : 0≤z.re) : ‖f z‖≤d⁻¹ := by
    rw [show ‖f z‖=‖P z-a‖⁻¹ by simp [f]]
    exact inv_anti₀ dp (away z h)
  have side (ε : ℝ) (ep : 0<ε) : ∃ T : ℝ,∀ t : ℝ,T≤|t| → ‖f (t*I)‖≤ε := by
    obtain ⟨T,hT⟩ := edge (‖a‖+ε⁻¹)
    refine ⟨T,?_⟩
    intro t h
    have tri := norm_sub_norm_le (P ((t:ℂ)*I)) a
    have ge : ε⁻¹≤‖P ((t:ℂ)*I)-a‖ := by linarith [hT t h]
    simpa [f] using inv_anti₀ (inv_pos.mpr ep) ge
  intro L
  let B := max L 0+‖a‖+1
  have bp : 0<B := by dsimp [B]; positivity
  obtain ⟨R,hR⟩ := closed_right_halfplane_boundary_decay hd bd side B⁻¹ (inv_pos.mpr bp)
  refine ⟨R,?_⟩
  intro z h hz
  have val : ‖P z-a‖⁻¹≤B⁻¹ := by simpa [f] using hR z h hz
  have A : B≤‖P z-a‖ := by simpa using inv_anti₀ (inv_pos.mpr (dp.trans_le (away z h))) val
  have tri := norm_sub_le (P z) a
  dsimp [B] at A
  linarith [le_max_left L 0]

/-- Boundary height properness follows by controlling individual physical
level intersections, hence the same holds on the entire Gauss branch. -/
theorem gauss_patch_coordinate_proper_of_height_levels {P : ℂ→ℂ}
    (hp : DiffContOnCl ℂ P {z : ℂ | 0<z.re}) {a : ℂ} {d : ℝ}
    (dp : 0<d) (away : ∀ z : ℂ,0≤z.re → d≤‖P z-a‖)
    (hc : Continuous (fun t : ℝ => (P (t*I)).re))
    (above : ∀ L : ℝ, ∃ t : ℝ, L<(P (t*I)).re)
    (below : ∀ L : ℝ, ∃ t : ℝ, (P (t*I)).re<L)
    (levels : ∀ c : ℝ, ∃ T : ℝ, ∀ t : ℝ, T≤|t| → (P (t*I)).re≠c) :
    ∀ L : ℝ, ∃ R : ℝ, ∀ z : ℂ, 0≤z.re → R≤‖z‖ → L≤‖P z‖ := by
  apply gauss_patch_coordinate_proper hp dp away
  intro L
  obtain ⟨T,hT⟩ := proper_boundary_height_of_level_intersections hc above below levels L
  exact ⟨T,fun t ht => (hT t ht).trans (Complex.abs_re_le_norm _)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.gauss_patch_coordinate_proper
#print axioms TwoAxisHelicoid.Paper.gauss_patch_coordinate_proper_of_height_levels
