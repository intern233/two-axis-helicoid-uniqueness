import TwoAxisHelicoid.PaperBlowdownLocalDisks
import TwoAxisHelicoid.ConnectedPlaneComplementDisk

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology

/-- Every component of every ball avoiding one fixed compact genus
core is an open disk. The cutting radius need not be a regular value.
The full loop contraction is supplied by the Riemann mapping proof
on the bounded planar domain, not by a Jordan-loop assumption. -/
theorem paper_all_ball_components_outside_core_are_open_disks (s : PaperSurface) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ B : ℝ, 0<B ∧ ∀ (r : ℝ) (c : E3), B+r≤‖c‖ →
      ∀ p : s.carrier, X p∈ball c r →
        Nonempty (connectedComponentIn (X ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  intro X
  obtain ⟨j,B,embedding,_,positive,cuts⟩ := paper_ball_components_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B,positive,?_⟩
  intro r c far p inside
  obtain ⟨W,openW,connectedW,compactW,outsideW,same⟩ := cuts r c far p inside
  let V := connectedComponentIn (X ⁻¹' ball c r) p
  have equal : j '' W=(OnePoint.some : s.carrier → OnePoint s.carrier) '' V := same
  let h : W ≃ₜ V := ((embedding.isEmbedding.homeomorphImage W).trans
    (Homeomorph.setCongr equal)).trans (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage V).symm
  obtain ⟨D⟩ := bounded_connected_plane_complement_open_disk openW connectedW
    (compactW.isBounded.subset subset_closure) (plane_complement_of_spherical_complement openW compactW outsideW)
  exact ⟨h.symm.trans D⟩

/-- The local simply connected topology required by finite-genus
blowdown theory holds uniformly off the origin, for a fixed radius
and for every center at distance at least `δ`. No transversality or
curvature hypothesis is needed. -/
theorem paper_blowdowns_uniform_open_disks (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {δ : ℝ} (δp : 0<δ) :
    ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ → ∀ r : ℝ, r≤δ/2 →
      ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈ball c r →
        Nonempty (connectedComponentIn
          ((fun q => a n • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  let X := coordinateToEuclidean ∘ s.position
  obtain ⟨B,_,disks⟩ := paper_all_ball_components_outside_core_are_open_disks s
  have limit : Tendsto (fun n => a n*B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
  have eventual : ∀ᶠ n in atTop, a n*B<δ/2 := (tendsto_order.mp limit).2 _ (half_pos δp)
  filter_upwards [eventual] with n hn
  intro c hc r hr p inside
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
    nlinarith
  have pin : X p∈ball ((a n)⁻¹ • c) (r/a n) := by
    apply (show p∈((fun q => a n • X q) ⁻¹' ball c r) ↔ p∈X ⁻¹' ball ((a n)⁻¹ • c) (r/a n) from
      Iff.of_eq (congrArg (fun U => p∈U) sets)).mp
    exact inside
  obtain ⟨D⟩ := disks (r/a n) ((a n)⁻¹ • c) nearCore p pin
  exact ⟨(Homeomorph.setCongr (congrArg (fun U => connectedComponentIn U p) sets)).trans D⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_all_ball_components_outside_core_are_open_disks
#print axioms TwoAxisHelicoid.Paper.paper_blowdowns_uniform_open_disks
