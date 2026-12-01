import TwoAxisHelicoid.PaperCenteredEndDisks
import Mathlib.Topology.MetricSpace.Sequences

/-! Actual local disk topology for homothetic shrinkings of a raw paper
surface, uniformly away from the point to which its compact genus core
collapses. This is an input for the finite-genus lamination theorem;
it does not assert the still missing lamination conclusion. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

private theorem positive_dilation_distance (a : ℝ) (ha : 0<a)
    (x c : E3) : dist (a • x) c=a*dist x (a⁻¹ • c) := by
  calc dist (a • x) c=‖a • (x-a⁻¹ • c)‖ := by
         rw [dist_eq_norm,smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
       _=a*dist x (a⁻¹ • c) := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]

/-- A uniform compact-core bound survives every positive dilation. A
single transverse radius works for every component of the indicated
scaled ball; its disk and boundary/interior identification are actual. -/
theorem paper_dilated_regular_ball_disks (s : PaperSurface) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ B : ℝ, 0<B ∧ ∀ a : ℝ, 0<a → ∀ c : E3, ∀ r : ℝ, 0<r →
      a*B+2*r≤‖c‖ → ∃ ρ∈Ioo r (2*r),
        ∀ p : s.carrier, a • X p∈ball c ρ →
          let V := connectedComponentIn ((fun q => a • X q) ⁻¹' ball c ρ) p
          (∀ q∈frontier V, a • X q∈sphere c ρ) ∧
          ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
            ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  intro X
  let : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨B,Bp,cuts⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B,Bp,?_⟩
  intro a ap c r rp far
  obtain ⟨R,bounds,transverse⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal
    (a⁻¹ • c) (div_nonneg rp.le ap.le) (by apply (div_lt_div_iff_of_pos_right ap).mpr; linarith : r/a<2*r/a)
  have Rp : 0<R := (div_pos rp ap).trans bounds.1
  have nearCore : B+R≤‖a⁻¹ • c‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ap),inv_mul_eq_div]
    apply (le_div_iff₀ ap).mpr
    have upper := (lt_div_iff₀ ap).mp bounds.2
    nlinarith
  refine ⟨a*R,⟨?_,?_⟩,?_⟩
  · have h := (div_lt_iff₀ ap).mp bounds.1
    nlinarith
  · have h := (lt_div_iff₀ ap).mp bounds.2
    nlinarith
  intro p pin V
  have sets : ((fun q => a • X q) ⁻¹' ball c (a*R))=X ⁻¹' ball (a⁻¹ • c) R := by
    ext q
    simp only [mem_preimage,mem_ball,positive_dilation_distance a ap,mul_lt_mul_iff_right₀ ap]
  have inside : X p∈ball (a⁻¹ • c) R := by
    simpa only [mem_ball,positive_dilation_distance a ap,mul_lt_mul_iff_right₀ ap] using pin
  obtain ⟨edge,D,interior⟩ := cuts R Rp (a⁻¹ • c) nearCore transverse p inside
  have equal : V=connectedComponentIn (X ⁻¹' ball (a⁻¹ • c) R) p := by dsimp [V]; rw [sets]
  refine ⟨?_,?_⟩
  · intro q hq
    rw [mem_sphere,positive_dilation_distance a ap]
    have eq := mem_sphere.mp (edge q (equal ▸ hq))
    change dist (X q) (a⁻¹ • c)=R at eq
    rw [eq]
  · let D' : closedBall (0:ℂ) 1 ≃ₜ closure V :=
      D.trans (Homeomorph.setCongr (congrArg closure equal.symm))
    refine ⟨D',fun z => ?_⟩
    change z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V
    rw [equal]
    exact interior z

/-- All positive homothetic shrinkings of the actual surface are
uniformly locally disk-like outside any fixed neighborhood of the
collapsed core. The radius is independent of the index and the center. -/
theorem paper_blowdowns_uniform_local_disks (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {δ : ℝ} (δp : 0<δ) :
    ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ →
      ∃ ρ∈Ioo (δ/8) (δ/4), ∀ p : s.carrier,
        a n • coordinateToEuclidean (s.position p)∈ball c ρ →
          let V := connectedComponentIn
            ((fun q => a n • coordinateToEuclidean (s.position q)) ⁻¹' ball c ρ) p
          (∀ q∈frontier V, a n • coordinateToEuclidean (s.position q)∈sphere c ρ) ∧
          ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
            ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  obtain ⟨B,_,disks⟩ := paper_dilated_regular_ball_disks s
  have limit : Tendsto (fun n => a n*B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
  have eventual : ∀ᶠ n in atTop, a n*B<δ/2 := (tendsto_order.mp limit).2 _ (half_pos δp)
  filter_upwards [eventual] with n hn
  intro c hc
  obtain ⟨ρ,bounds,data⟩ := disks (a n) (positive n) c (δ/8) (by positivity)
    (by linarith : a n*B+2*(δ/8)≤‖c‖)
  refine ⟨ρ,?_,data⟩
  constructor
  · exact bounds.1
  · linarith [bounds.2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_dilated_regular_ball_disks
#print axioms TwoAxisHelicoid.Paper.paper_blowdowns_uniform_local_disks
