import TwoAxisHelicoid.PaperAConcentratingCoreOfAnyFirstMergerHasStrictlyPositiveMaterialCurvatureNearSomePointOfEveryPrescribedHeightAtUniformlyProportionalDistance
import TwoAxisHelicoid.PaperUniformCurvatureLowerThresholdsOnAllIntermediateLengthsFromPositiveThresholdsOnEveryVanishingConcentratingSequenceOfScales
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants :
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3},w≠0→inner ℝ w n=0→IsFlatBlowdownPlane D.atlas n 0→
    ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∃M>0,∃ρ>0,∃ε>0,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (X i p) w<ρ → ∀t:ℝ,0<t→t<ρ→M<t*κ i p→
      ∃q:s.carrier,dist (X i q) (X i p)<C*t ∧ t/2< inner ℝ n (X i q-X i p) ∧ inner ℝ n (X i q-X i p)<2*t ∧ ε≤t*κ i q := by
  classical
  obtain ⟨C,cp,all⟩:=every_horizontal_height_of_every_intermediate_concentrating_core_zoom_has_material_with_persistent_positive_curvature_arbitrarily_near_a_mark_at_proportional_distance_from_its_origin
  refine ⟨C+1,by linarith,?_⟩
  intro s core a D w n nz wh flat ν normal X κ
  let V:=s.carrier×Set.Ioi (0:ℝ)
  let d:=fun i (v:V)=>max (dist (X i v.1) w) (v.2:ℝ)
  let c:=fun i (v:V)=>(v.2:ℝ)*κ i v.1
  let P:=fun i (v:V)(e:ℝ)=>∃q:s.carrier,dist (X i q) (X i v.1)<(C+1)*(v.2:ℝ) ∧
    (v.2:ℝ)/2< inner ℝ n (X i q-X i v.1) ∧ inner ℝ n (X i q-X i v.1)<2*(v.2:ℝ) ∧ e≤(v.2:ℝ)*κ i q
  have down:∀i v {e f:ℝ},e≤f→P i v f→P i v e:=by
    rintro i v e f le ⟨q,rad,lo,hi,cap⟩
    exact ⟨q,rad,lo,hi,le.trans cap⟩
  have test:∀v:ℕ→V,Tendsto (fun i=>d i (v i)) (D.l:Filter ℕ) (𝓝 0)→Tendsto (fun i=>c i (v i)) (D.l:Filter ℕ) atTop→∃ε>0,∀ᶠ i in (D.l:Filter ℕ),P i (v i) ε:=by
    intro v dz grow
    let t:=fun i=>(v i).2.val
    let p:=fun i=>(v i).1
    have tp(i:ℕ):0<t i:=(v i).2.property
    have tz:Tendsto t (D.l:Filter ℕ) (𝓝 0):=squeeze_zero (fun i=>(tp i).le) (fun i=>le_max_right _ _) dz
    have ow:Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w):=tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun i=>dist_nonneg) (fun i=>le_max_left _ _) dz)
    obtain ⟨y,small,level,keep⟩:=all D nz wh flat normal p tp tz ow grow 1 zero_lt_one
    obtain ⟨ε,ep,many⟩:=keep (1/4) (by norm_num)
    refine ⟨ε,ep,many.mono ?_⟩
    rintro i ⟨q,near,low⟩
    let u:=(t i)⁻¹ • (X i q-X i (p i))
    change dist u y<1/4 at near
    have yn:‖y‖≤C:=by simpa only [mul_one] using small
    have rad:‖u‖<C+1:=by
      have tri:=dist_triangle u y 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [near,yn,tri]
    have dot:=abs_real_inner_le_norm n (u-y)
    rw [flat.1,one_mul,inner_sub_right,level,←dist_eq_norm] at dot
    have ang:=abs_le.mp dot
    change |inner ℝ n u-1|≤dist u y at dot
    have un:‖u‖=dist (X i q) (X i (p i))/t i:=by dsimp only [u];rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp i)).le,←dist_eq_norm,div_eq_inv_mul]
    have uh:inner ℝ n u=inner ℝ n (X i q-X i (p i))/t i:=by dsimp only [u];rw [real_inner_smul_right,div_eq_inv_mul]
    rw [un] at rad
    have hi:inner ℝ n u<2:=by linarith only [ang.2,near]
    have lo:(1/2:ℝ)< inner ℝ n u:=by linarith only [ang.1,near]
    rw [uh] at hi lo
    refine ⟨q,(div_lt_iff₀ (tp i)).mp rad,?_,(div_lt_iff₀ (tp i)).mp hi,low⟩
    change t i/2< inner ℝ n (X i q-X i (p i))
    linarith only [(lt_div_iff₀ (tp i)).mp lo]
  obtain ⟨M,mp,ρ,rp,ε,ep,result⟩:=eventual_positive_tests_on_every_approaching_concentrating_sequence_give_one_common_positive_threshold_for_every_nearby_material_test_with_sufficient_concentration ((core,⟨1,(show (0:ℝ)<1 from zero_lt_one)⟩):V) D.l D.finer d c (fun i v=>dist_nonneg.trans (le_max_left _ _)) P down test
  refine ⟨M,mp,ρ,rp,ε,ep,result.mono ?_⟩
  intro i ok p close t pos near high
  exact ok (p,⟨t,pos⟩) (max_lt close near) high
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants
