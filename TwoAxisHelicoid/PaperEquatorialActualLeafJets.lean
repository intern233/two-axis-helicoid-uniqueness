import TwoAxisHelicoid.PaperRawEquatorialGaussPatches
import TwoAxisHelicoid.PaperParabolicNormalizedGaussPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem raw_equatorial_centered_leaf_jets
    (s:PaperSurface) {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (iso:S⊆{0})
    (m:E3)(flat:IsFlatBlowdownPlane A m 0):
    ∃η k:ℝ,0<η ∧ 0<k ∧ ∀y∈L\S,y≠0→|inner ℝ y m|≤η*‖y‖→∃B:PhysicalGaussPatch k⁻¹,ContDiffAt ℝ ∞ B.W 0 ∧ B.W 0=‖y‖⁻¹ • y ∧
      (∀ᶠ w:ℂ in 𝓝 0,‖y‖ • B.W w∈A.leaf y) ∧
      (∀v:ℂ,∃u∈A.tangentPlane y,coordinateToEuclidean u=fderiv ℝ B.W 0 v) ∧
      ∀v:ℂ,k/2*‖v‖≤‖fderiv ℝ B.W 0 v‖:=by
  obtain ⟨η,k,ep,kp,_,patch⟩:=raw_equatorial_angular_finite_gauss_patches s A finer shrinks regular hits outside iso
  refine ⟨η,k,ep,kp,?_⟩
  intro y reg yn low
  obtain ⟨Q,g,ag,gb,dg⟩:=patch m flat y reg.1 yn low
  obtain ⟨B,eq,smooth,center,dB⟩:=parabolic_normalized_gauss_patch yn Q g ag gb dg
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let W:=coordinateToEuclidean ∘ Q.position
  have base:W 0=y:=Q.center
  have cont:ContinuousAt W 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 zero).continuousAt
  have away:∀ᶠ t in 𝓝 (0:ℂ),W t≠0:=cont (isOpen_compl_singleton.mem_nhds (base.symm ▸ yn))
  obtain ⟨d,dp,db⟩:=Metric.mem_nhds_iff.mp (away.and (isOpen_ball.mem_nhds zero))
  have sub:ball (0:ℂ) d⊆ball 0 (1/4096):=fun t ht=>(db ht).2
  have valid (t:ℂ) (ht:t∈ball 0 d):W t∈L\S:=⟨Q.in_limit _ (sub ht),fun sing=>(db ht).1 (iso sing)⟩
  have stays:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self y) Q isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self dp) sub valid
  refine ⟨B,smooth,center,?_,?_,?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp)] with w hw
    rw [eq];change ‖y‖ • ‖y‖⁻¹ • W w∈A.leaf y
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr yn)];exact stays w hw
  · intro v
    refine ⟨‖y‖⁻¹ • fderiv ℝ Q.position 0 v,?_,?_⟩
    · rw [←A.tangentPlane_eq_of_patch reg Q zero Q.center]
      exact Submodule.smul_mem _ _ ⟨v,rfl⟩
    · rw [map_smul,dB]
  · intro v
    rw [B.physical_speed (inv_pos.mpr kp) zero,inv_inv]
    nlinarith [mul_nonneg (mul_nonneg kp.le (normSq_nonneg (B.G 0))) (norm_nonneg v)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_equatorial_centered_leaf_jets
