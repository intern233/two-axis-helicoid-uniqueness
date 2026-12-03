import TwoAxisHelicoid.PaperTwistingConePhysicalSigns
import TwoAxisHelicoid.PaperCentralPhysicalLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric
open scoped Topology ContDiff

/-- In the original conformal end chart, the two actual exterior graphs
supply exactly the signed-normal implication needed by the central
nonlinear comparison, with physical height and Euclidean horizontal radius. -/
theorem PhysicalTwistingConeData.measured_cone_in_original_chart {M : Set E3}
    (d : PhysicalTwistingConeData M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    (E : PuncturedComplexEnd M) {W : ℂ → ℂ} (mer : MeromorphicAt W 0) (b : ℝ)
    (axis : ∀ᶠ z in 𝓝[≠] (0:ℂ), (W z-I*(b/2:ℝ)).im=0 ↔
      (E.coord.symm z:E3) 0=0 ∧ (E.coord.symm z:E3) 1=0) :
    let Y := (fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm
    ∃ (direct upper : Bool) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (if upper then 0 < (W z-I*(b/2:ℝ)).im else (W z-I*(b/2:ℝ)).im < 0) →
        (if direct then 0 ≤ (N (E.coord.symm z:E3)) 2 else (N (E.coord.symm z:E3)) 2 ≤ 0) →
        centralHorizontalSquare Y z ≤ (A+B*|Y z 2|)^2 := by
  intro Y
  let y := fun p : M => (W (E.coord p)-I*(b/2:ℝ)).im
  have src : E.coord.source ∈ cocompact M := by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  have tc : Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,by filter_upwards [src] with p hp using E.coord_ne_zero hp⟩
  have cy : ∀ᶠ p in cocompact M, ContinuousAt y p := by
    filter_upwards [src,tc.eventually mer.eventually_analyticAt] with p hp aw
    exact continuous_im.continuousAt.comp ((aw.continuousAt.sub continuousAt_const).comp (E.coord.continuousAt hp))
  have onAxis : ∀ᶠ p in cocompact M, y p = 0 → (p:E3) ∈ x3Axis := by
    filter_upwards [src,tc.eventually axis] with p hp round h0
    have a := round.mp h0
    rw [E.coord.left_inv hp] at a
    refine ⟨(p:E3) 2,?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact a.1.symm
    · exact a.2.symm
    · rfl
  obtain ⟨s,t,A,B,sp,tp,ap,bp,cone⟩ := d.choose_normal_sides normal y cy onAxis
  refine ⟨decide (t=(-1)),decide (s=1),A,B,ap,bp,?_⟩
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  filter_upwards [E.from_zero.eventually cone,target] with z h hz
  intro side pole
  have hY : y (E.coord.symm z) = (W z-I*(b/2:ℝ)).im := by simp only [y,E.coord.right_inv hz]
  have hs : 0 < s*y (E.coord.symm z) := by
    rw [hY]
    rcases sp with rfl|rfl <;> norm_num at side ⊢ <;> exact side
  have ht : t*((N (E.coord.symm z:E3)) 2) ≤ 0 := by
    rcases tp with rfl|rfl <;> norm_num at pole ⊢ <;> exact pole
  have bound := h hs ht
  have sqr := pow_le_pow_left₀ (show 0 ≤ physicalHorizontalRadius (E.coord.symm z) from norm_nonneg _) bound 2
  change _ ≤ (A+B*|(E.coord.symm z:E3) 2|)^2
  refine le_trans ?_ sqr
  apply le_of_eq
  unfold centralHorizontalSquare physicalHorizontalRadius
  rw [Complex.sq_norm]
  rfl

end TwoAxisHelicoid.Paper
