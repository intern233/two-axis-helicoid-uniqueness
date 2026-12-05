import TwoAxisHelicoid.PaperTheExactOriginalSourceMeridiansReachingAConcentratingSecondaryColumnDoSoUniformlyOnEveryCompactAngularFamilyAwayFromOneFixedExceptionalRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- One moving angular tolerance controls the exceptional gap, source depth, and physical concentration radius simultaneously. The high-curvature center is real and is chosen within that same shrinking ball. -/
theorem FirstMergerRawBlowdown.all_exact_meridians_outside_one_shrinking_angular_gap_hit_a_single_shrinking_secondary_ball_at_a_genuine_first_merger_column_with_vanishing_source_depth
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){S:ChartedSpace ℂ s.image}(hS:IsComplexStructureOf s.image N S)
    (j:s.carrier≃ₜs.image)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph s.image ℂ){r R:ℝ}(rp:0<r)(rR:r<R)
    (ad:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω s.image)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (cofinal:∀K:Set s.image,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (core:IsCompact d.sourceᶜ)(lim:Tendsto (fun p:s.image=>‖d p‖) (cocompact s.image) (𝓝 r))
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(nz:w≠0)(ws:w∈D.P)(level:inner ℝ w n=0):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>a i/t i) (D.l:Filter ℕ) (𝓝 0) ∧
      (0:E3)∈ActualSecondaryCurvatureConcentrations s a t (fun _=>w) (D.l:Filter ℕ) ∧
      ∃(e:ℂ)(ε:ℕ→ℝ),‖e‖=r ∧ (∀i,0<ε i) ∧ Tendsto ε (D.l:Filter ℕ) (𝓝 0) ∧ ∀ᶠ i in (D.l:Filter ℕ),
        let Z:=fun q:s.carrier=>(t i)⁻¹ • (X i q-w)
        a i/t i<(ε i)^2 ∧ (∃p:s.carrier,‖Z p‖<ε i ∧ (ε i)⁻¹^2<t i*κ i p) ∧
        ∀u:ℂ,‖u‖=r→ε i≤dist u e→∃q:s.carrier,‖Z q‖<ε i ∧ j q∈d.source ∧ r<‖d (j q)‖ ∧ ‖d (j q)‖<r+ε i ∧
          ∃h:ℝ,1<h ∧ d (j q)=h • u:=by
  intro X κ
  obtain ⟨t,tp,tz,az,sing,e,en,uniform⟩:=D.one_true_concentrating_secondary_column_is_reached_uniformly_by_all_original_exact_meridians_in_each_compact_angular_family_away_from_one_exception normal hS j jp d rp rR ad target cofinal core lim flat nz ws level
  let δ:=fun k:ℕ=>1/((k:ℝ)+1)
  have dp(k:ℕ):0<δ k:=by dsimp only [δ];positivity
  let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (X i q-w)
  let P:=fun k i=>a i/t i<(δ k)^2 ∧ (∃p:s.carrier,‖Z i p‖<δ k ∧ (δ k)⁻¹^2<t i*κ i p) ∧
    ∀u:ℂ,‖u‖=r→δ k≤dist u e→∃q:s.carrier,‖Z i q‖<δ k ∧ j q∈d.source ∧ r<‖d (j q)‖ ∧ ‖d (j q)‖<r+δ k ∧ ∃h:ℝ,1<h ∧ d (j q)=h • u
  have modulus(i:ℕ)(q:s.carrier):dist (X i q) w=t i*‖Z i q‖:=by
    rw [show Z i q=(t i)⁻¹ • (X i q-w) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp i)).le,←mul_assoc,mul_inv_cancel₀ (tp i).ne',one_mul,dist_eq_norm]
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),P k i:=by
    let K:=sphere (0:ℂ) r ∩ (ball e (δ k))ᶜ
    have ck:IsCompact K:=(isCompact_sphere _ _).inter_right isOpen_ball.isClosed_compl
    have radii(z:ℂ)(zk:z∈K):‖z‖=r:=mem_sphere_zero_iff_norm.mp zk.1
    have except:e∉K:=fun h=>h.2 (mem_ball_self (dp k))
    have chart:=blowdown_points_away_from_origin_in_collar d core target lim D.marks.positive (D.marks.shrinks.mono_left D.finer) (half_pos (norm_pos_iff.mpr nz)) (dp k)
    have small:Tendsto (fun i=>t i*δ k) (D.l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using tz.mul_const (δ k)
    filter_upwards [uniform (ball 0 (δ k)) (ball_mem_nhds _ (dp k)) K ck radii except,sing (δ k) (dp k) ((δ k)⁻¹^2),
      az.eventually_lt_const (sq_pos_of_pos (dp k)),chart,small.eventually_lt_const (half_pos (norm_pos_iff.mpr nz))] with i rays ⟨p,pin,high⟩ ratio tail bound
    refine ⟨ratio,⟨p,by simpa only [dist_zero_right] using pin,high⟩,?_⟩
    intro u un outside
    have um:u∈K:=⟨mem_sphere_zero_iff_norm.mpr un,fun h=>outside.not_gt (mem_ball.mp h)⟩
    obtain ⟨q,inside,src,hit⟩:=rays u um
    have smallQ:‖Z i q‖<δ k:=mem_ball_zero_iff.mp inside
    have far:‖w‖/2≤‖a i • (j q:E3)‖:=by
      rw [jp];change ‖w‖/2≤‖X i q‖
      have tri:=dist_triangle w (X i q) 0
      rw [dist_comm w (X i q),dist_zero_right,dist_zero_right,modulus] at tri
      linarith only [tri,bound,mul_lt_mul_of_pos_left smallQ (tp i)]
    obtain ⟨_,low,up⟩:=tail (j q) far
    exact ⟨q,smallQ,src,low,up,hit⟩
  obtain ⟨k,kg,chosen⟩:=diverging_diagonal_of_eventually_each D.finer P each
  exact ⟨t,tp,tz,az,sing,e,δ ∘ k,en,fun i=>dp (k i),tendsto_one_div_add_atTop_nhds_zero_nat.comp kg,chosen⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.all_exact_meridians_outside_one_shrinking_angular_gap_hit_a_single_shrinking_secondary_ball_at_a_genuine_first_merger_column_with_vanishing_source_depth
