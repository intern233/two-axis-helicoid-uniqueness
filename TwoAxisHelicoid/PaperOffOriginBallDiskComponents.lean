import TwoAxisHelicoid.PaperBlowdownUniformDiskTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology

/-- An arbitrary fixed Euclidean ball whose closure misses the origin
has only genuine disk components on every sufficiently far blowdown. -/
theorem actual_off_origin_ball_eventually_has_disk_components (s:PaperSurface)
    (a:ℕ→ℝ) (positive:∀ n,0<a n) (shrinks:Tendsto a atTop (𝓝 0))
    (c:E3) (r:ℝ) (margin:r<‖c‖) :
    ∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈ball c r →
      Nonempty (connectedComponentIn
        ((fun q=>a n • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨B,_,disks⟩:=paper_all_ball_components_outside_core_are_open_disks s
  have limit:Tendsto (fun n=>a n*B) atTop (𝓝 0):=by simpa using shrinks.mul_const B
  filter_upwards [(tendsto_order.mp limit).2 _ (sub_pos.mpr margin)] with n hn
  intro p inside
  have distance (q : s.carrier) : dist (a n • X q) c=a n*dist (X q) ((a n)⁻¹ • c) := by
    calc dist (a n • X q) c=‖a n • (X q-(a n)⁻¹ • c)‖ := by
           rw [dist_eq_norm,smul_sub,smul_smul,mul_inv_cancel₀ (positive n).ne',one_smul]
         _=a n*dist (X q) ((a n)⁻¹ • c) := by
           rw [norm_smul,Real.norm_eq_abs,abs_of_pos (positive n),dist_eq_norm]
  have sets : ((fun q => a n • X q) ⁻¹' ball c r)=X ⁻¹' ball ((a n)⁻¹ • c) (r/a n) := by
    ext q
    simp only [mem_preimage,mem_ball,distance,lt_div_iff₀ (positive n)]
    rw [mul_comm]
  have nearCore : B+r/a n≤‖(a n)⁻¹ • c‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (positive n)),inv_mul_eq_div]
    apply (le_div_iff₀ (positive n)).mpr
    rw [add_mul,div_mul_cancel₀ _ (positive n).ne']
    nlinarith only [hn]
  have pin : X p∈ball ((a n)⁻¹ • c) (r/a n) := by
    apply (show p∈((fun q => a n • X q) ⁻¹' ball c r) ↔ p∈X ⁻¹' ball ((a n)⁻¹ • c) (r/a n) from
      Iff.of_eq (congrArg (fun U => p∈U) sets)).mp
    exact inside
  obtain ⟨D⟩ := disks (r/a n) ((a n)⁻¹ • c) nearCore p pin
  exact ⟨(Homeomorph.setCongr (congrArg (fun U => connectedComponentIn U p) sets)).trans D⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_off_origin_ball_eventually_has_disk_components
