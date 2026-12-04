import TwoAxisHelicoid.PaperParabolicNormalizedGaussPatch
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem BlowdownRegularAtlas.parabolic_centered_leaf_jets
    {s:PaperSurface} {C R₀:ℝ} (cp:0<C) (quad:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {a:ℕ→ℝ} (shrinks:Tendsto a atTop (𝓝 0)) {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∉V) :
    ∃k:ℝ,0<k ∧ ∀y∈L\S,y≠0→∃B:PhysicalGaussPatch k⁻¹,ContDiffAt ℝ ∞ B.W 0 ∧ B.W 0=‖y‖⁻¹ • y ∧
      (∀ᶠ w:ℂ in 𝓝 0,‖y‖ • B.W w∈A.leaf y) ∧
      (∀v:ℂ,∃u∈A.tangentPlane y,coordinateToEuclidean u=fderiv ℝ B.W 0 v) ∧
      ∀v:ℂ,k/2*‖v‖≤‖fderiv ℝ B.W 0 v‖:=by
  obtain ⟨k,kp,_,patch⟩:=quadratic_decay_gives_actual_annular_scale_patch s cp quad A.positive shrinks finer hits outside
  refine ⟨k,kp,?_⟩
  intro y reg yn
  obtain ⟨Q,g,ag,gb,dg⟩:=patch y reg.1 yn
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
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.parabolic_centered_leaf_jets
