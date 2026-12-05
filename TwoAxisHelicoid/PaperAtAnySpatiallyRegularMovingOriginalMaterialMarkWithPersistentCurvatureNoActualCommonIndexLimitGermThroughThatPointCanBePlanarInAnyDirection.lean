import TwoAxisHelicoid.PaperPersistentCurvatureInTranslatedAndRenormalizedOriginalMaterialBallsProducesATrueCommonIndexLimitDiskWithNonconstantAnalyticGaussData
import TwoAxisHelicoid.PaperNormalizedFlatGaussGerm
import TwoAxisHelicoid.PaperAPlanarGermOrLocalHeightExtremumOfOneTranslatedOriginalLimitDiskPropagatesOverEveryActualMinimalDiskMeetingItAtTheSamePoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem a_mark_with_positive_limiting_material_curvature_in_a_true_regular_window_excludes_every_centered_original_planar_germ_in_every_direction
    (s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i){R B ε:ℝ}(rp:0<R)(ep:0<ε):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    ∀{c:Fin 3→ℝ},Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),∀z:s.carrier,dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R → surfaceCurvatureScale (Y i) z≤B) →
    (∀ᶠ i in (l:Filter ℕ), ε≤ surfaceCurvatureScale (Y i) (p i)) →
    ∀n:E3,‖n‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s q b l n h (coordinateToEuclidean c) := by
  intro Y c cv bounds low n unit h flat
  let μ:=max (2/R) (max 1 B)
  have mp:0<μ:=(div_pos (by norm_num) rp).trans_le (le_max_left _ _)
  have cap:B≤μ:=(le_max_right _ _).trans (le_max_right _ _)
  have room:2≤μ*R:=(div_le_iff₀ rp).mp (le_max_left _ _)
  have em:0<ε/μ:=div_pos ep mp
  have bounds':∀ᶠ i in (l:Filter ℕ),0<b i ∧ ε/μ≤ surfaceCurvatureScale s.position (p i)/(μ*b i) ∧
      ∀z:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (μ*b i) z)‖≤1 → surfaceCurvatureScale (centeredCurvatureDilation s.position (p i) (μ*b i)) z≤2:=by
    filter_upwards [bounds,low] with i good hi
    have pos:=bp i
    change ε≤ surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) (p i) at hi
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) (p i) pos] at hi
    refine ⟨pos,?_,?_⟩
    · rw [mul_comm μ,←div_div]
      exact div_le_div_of_nonneg_right hi mp.le
    intro z inside
    let W:=centeredCurvatureDilation s.position (p i) (μ*b i)
    have rep:W z=μ • (Y i z-Y i (p i)):=by
      dsimp only [W,Y,centeredCurvatureDilation]
      rw [←smul_sub,sub_sub_sub_cancel_right,smul_smul]
    change ‖coordinateToEuclidean (W z)‖≤1 at inside
    rw [rep,map_smul,map_sub,norm_smul,Real.norm_of_nonneg mp.le,←dist_eq_norm] at inside
    have near:dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R:=by
      apply (mul_lt_mul_iff_right₀ mp).mp
      linarith only [room,inside]
    have old:=good z near
    change surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) z≤B at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) z pos] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) z (mul_pos mp pos)]
    apply (div_le_iff₀ (mul_pos mp pos)).mpr
    calc
      surfaceCurvatureScale s.position z ≤ B*b i := (div_le_iff₀ pos).mp old
      _ ≤ μ*b i := mul_le_mul_of_nonneg_right cap pos.le
      _ ≤ 2*(μ*b i) := by linarith only [mul_pos mp pos]

  obtain ⟨Q,g,_,cen,ag,ng,der⟩:=original_material_curvature_bounded_below_at_a_regular_moving_mark_yields_a_centered_limit_disk_through_it_with_a_nonzero_gauss_jet s l q p b μ mp em cv bounds'
  rw [←cen] at flat
  have same:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n h (mem_ball_self Q.positive) flat
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  have near:∀ᶠ z in 𝓝 (0:ℂ),∀v:ℂ,inner ℝ (coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g z) 1) v)) n=0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) Q.positive] with z hz
    have eq:(T ∘ Q.position)=ᶠ[𝓝 z] fun _=>h:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact same w hw
    have dd:=(T.hasFDerivAt.comp z (der z hz)).fderiv
    have zmap:=eq.fderiv_eq (𝕜:=ℝ)
    rw [dd,(hasFDerivAt_const h z).fderiv] at zmap
    intro v
    have orth:=DFunLike.congr_fun zmap v
    change inner ℝ n (coordinateToEuclidean (μ⁻¹ • nullRealDerivative (finiteGaussTriple (g z) 1) v))=0 at orth
    rw [map_smul,real_inner_smul_right] at orth
    rw [real_inner_comm]
    exact (mul_eq_zero.mp orth).resolve_left (inv_ne_zero mp.ne')
  have gc:=analytic_normalized_gauss_constant_of_flat_germ Q.positive ag unit near
  have germ:g=ᶠ[𝓝 (0:ℂ)] fun _=>g 0:=by
    filter_upwards [ball_mem_nhds (0:ℂ) Q.positive] with z hz
    exact gc hz
  exact ng (germ.deriv_eq.trans (deriv_const _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_mark_with_positive_limiting_material_curvature_in_a_true_regular_window_excludes_every_centered_original_planar_germ_in_every_direction
