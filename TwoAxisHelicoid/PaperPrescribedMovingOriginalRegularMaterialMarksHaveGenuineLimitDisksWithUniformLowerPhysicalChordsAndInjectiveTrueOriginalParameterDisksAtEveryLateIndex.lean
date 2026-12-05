import TwoAxisHelicoid.PaperEveryCenteredMaterialDiskThroughTwoOrderedSecondarySingularLevelsStaysStrictlyBetweenThemAndPerScaleCurvatureControlGivesUniformProportionalPhysicalChordRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- Curvature control in a ball of radius twice the supplied physical
length gives lower and upper chord constants proportional to that very
length, even when it is arbitrarily large. -/
theorem prescribed_moving_regular_material_marks_have_genuine_limit_disks_and_injective_original_parameter_disks_with_the_same_two_sided_physical_chord_bounds :
    ∃δ>0,δ<1/4096 ∧ ∀(s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ){r:ℝ},0<r→
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    ∀{c:E3},Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀v:s.carrier,dist (Z i v) (Z i (p i))<2*r → surfaceCurvatureScale (Y i) v≤1/r) →
    ∃Q:CenteredOriginalLimitDisk s q b l,Q.radius=1/4096 ∧ coordinateToEuclidean (Q.position 0)=c ∧
      (∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
        r*(dist u v/4)≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
        dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤r*(20*dist u v)) ∧
      ∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=p i ∧ InjOn (Q.parameter i) (ball 0 Q.radius) ∧
        ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
          r*(dist u v/4)≤dist (Z i (Q.parameter i u)) (Z i (Q.parameter i v)) ∧
            dist (Z i (Q.parameter i u)) (Z i (Q.parameter i v))≤r*(20*dist u v) := by
  obtain ⟨δ,dp,dr,all⟩:=every_regular_moving_material_mark_in_one_fixed_normalization_has_a_centered_original_limit_disk_with_the_same_physical_chord_radius_and_constants
  refine ⟨δ,dp,dr,?_⟩
  intro s l q p b r rp Y Z c cv bound
  have pos:0<r⁻¹:=inv_pos.mpr rp
  have c0:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c.ofLp):=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp cv
  have H:=all s l q p b r⁻¹ pos c0
  obtain ⟨Q,eq,at0,chords,seeds⟩:=H (by
    filter_upwards [bound] with i ⟨bp,good⟩
    refine ⟨bp,?_⟩
    intro v inside
    let W:=centeredCurvatureDilation s.position (p i) (r⁻¹*b i)
    have rep:W v=r⁻¹ • (Y i v-Y i (p i)):=by
      dsimp only [W,Y,centeredCurvatureDilation];rw [←smul_sub,sub_sub_sub_cancel_right,smul_smul]
    change ‖coordinateToEuclidean (W v)‖≤1 at inside
    rw [rep,map_smul,map_sub,norm_smul,Real.norm_of_nonneg pos.le,←dist_eq_norm,inv_mul_eq_div] at inside
    have near:dist (Z i v) (Z i (p i))<2*r:=by linarith only [(div_le_iff₀ rp).mp inside,rp]
    have old:=good v near
    change surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) v≤1/r at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v bp,one_div] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) v (mul_pos pos bp)]
    exact (div_le_iff₀ (mul_pos pos bp)).mpr (((div_le_iff₀ bp).mp old).trans (by linarith only [mul_pos pos bp])))
  exact ⟨Q,eq,congrArg coordinateToEuclidean at0,by simpa only [inv_inv] using chords,by simpa only [inv_inv] using seeds⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.prescribed_moving_regular_material_marks_have_genuine_limit_disks_and_injective_original_parameter_disks_with_the_same_two_sided_physical_chord_bounds
