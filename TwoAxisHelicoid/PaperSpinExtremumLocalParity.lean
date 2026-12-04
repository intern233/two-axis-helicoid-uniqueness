import TwoAxisHelicoid.PaperSpinDiskCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- In the definite Morse disk, passing the critical height creates or
removes a single genuine embedded circle and contributes zero spin. -/
theorem spin_definite_morse_disk_crossing {f:Y→ℝ} {h s r R:ℝ} (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (disk:c.target=ball 0 R) (ss:s*s=1) (rp:0<r) (rr:r<R)
    (model : ∀w∈c.source,f w=h+s*(c w).re^2+s*(c w).im^2) :
    (c.source ∩ f ⁻¹' {h-s*r^2}=∅) ∧ ∃ u : SpinEmbeddedCircle Y,
      range u.curve.map=c.source ∩ f ⁻¹' {h+s*r^2} ∧ u.curve.spinValue E μ sq=0 := by
  have radial (w:Y) (ws:w∈c.source) : f w=h+s*‖c w‖^2 := by
    rw [model w ws,Complex.sq_norm,Complex.normSq_apply]
    ring
  have nz:s≠0 := by intro z;rw [z,zero_mul] at ss;exact zero_ne_one ss
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨ws,level⟩
    change f w=h-s*r^2 at level
    rw [radial w ws] at level
    have impossible : s*(‖c w‖^2+r^2)=0 := by linarith
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos rp))) ((mul_eq_zero.mp impossible).resolve_left nz)
  · have inside : sphere (0:ℂ) r⊆c.target := by
      rw [disk]
      exact sphere_subset_ball rr
    obtain ⟨u,inC,im⟩ := spin_embedded_coordinate_circle c rp inside
    refine ⟨u,?_,spin_embedded_curve_in_coordinate_disk_zero E μ sq c (rp.trans rr) disk u (fun q=>(inC q).1)⟩
    rw [im]
    ext w
    constructor
    · rintro ⟨ws,sph⟩
      have n : ‖c w‖=r := by simpa only [mem_preimage,mem_sphere,dist_zero_right] using sph
      exact ⟨ws,by change f w=h+s*r^2;rw [radial w ws,n]⟩
    · rintro ⟨ws,fy⟩
      change f w=h+s*r^2 at fy
      rw [radial w ws,add_right_inj] at fy
      have es := mul_left_cancel₀ nz fy
      have n : ‖c w‖=r := by nlinarith [norm_nonneg (c w)]
      exact ⟨ws,by simpa only [mem_preimage,mem_sphere,dist_zero_right] using n⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_definite_morse_disk_crossing
