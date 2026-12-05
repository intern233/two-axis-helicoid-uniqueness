import TwoAxisHelicoid.PaperTheMeasuredPlaneNormalsAtAllOriginalScalesStayInOneFixedConeOnceEveryTrackedFiniteAnnulusStrictlyImprovesItsOuterPlaneTilt
import TwoAxisHelicoid.PaperEveryClusterDirectionOfAccuratelySampledMovingOriginalCentralPlanesAtAnyTrueBlowdownIsTheGenuinePlaneNormalOfThatAtlas
import TwoAxisHelicoid.PaperPlaneNormalLimitsAtAllPositiveScales
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace
/-- A family of arbitrarily narrow cones may have a different center at
each radius. Compactness and the common outward tails select a single
unoriented limiting plane; orient the sampled normals consistently with it. -/
theorem narrower_and_narrower_tail_cones_for_true_material_plane_samples_yield_one_fixed_unit_direction_sampled_in_position_and_normal_at_every_original_scale
    {P:Type*}(X N:P→E3)(u:ℝ→E3)(sample:SamplesOriginalCentralPlanesAtVanishingScales X N u)
    (tails:∀ε>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∃m:E3,coreNormalDistance (u a) m≤ε ∧
      ∀r≥1,coreNormalDistance (u (a/r)) m≤ε):
    ∃n:E3,‖n‖=1 ∧ Tendsto (fun r=>coreNormalDistance (u r) n) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      originalPlaneNormalLimitAtAllScales X N n:=by
  let a(j:ℕ):ℝ:=1/((j:ℝ)+1)
  have ap(j:ℕ):0<a j:=by dsimp [a];positivity
  have lim:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,mem,φ,inc,subseq⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq (fun i=>show u (a i)∈sphere (0:E3) 1 from mem_sphere_zero_iff_norm.mpr (sample.1 _))
  have tilt:∀ε>0,∀ᶠ b in 𝓝[>] (0:ℝ),coreNormalDistance (u b) n<ε:=by
    intro ε ep
    obtain ⟨δ,dp,cover⟩:=tails (ε/4) (by positivity)
    have al:Tendsto (fun j=>a (φ j)) atTop (𝓝 0):=lim.comp inc.tendsto_atTop
    obtain ⟨j,aj,nj⟩:=((al.eventually (gt_mem_nhds dp)).and ((Metric.tendsto_nhds.mp subseq) (ε/4) (by positivity))).exists
    let b₀:=a (φ j)
    have pos:0<b₀:=ap _
    obtain ⟨m,initial,cone⟩:=cover b₀ ⟨pos,aj⟩
    have near:coreNormalDistance (u b₀) n<ε/4:=(min_le_left _ _).trans_lt (by simpa only [dist_eq_norm,Function.comp_apply,b₀] using nj)
    filter_upwards [Ioo_mem_nhdsGT pos] with b hb
    have one:1≤b₀/b:=(le_div_iff₀ hb.1).mpr (by simpa using hb.2.le)
    have law:=cone (b₀/b) one
    rw [div_div_eq_mul_div, mul_comm b₀ b, mul_div_cancel_right₀ _ pos.ne'] at law
    have cm:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u b) m (u b₀)
    rw [the_chord_distance_between_unoriented_physical_plane_normals_is_symmetric m (u b₀)] at cm
    have endp:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u b) (u b₀) n
    linarith only [law,initial,cm,endp,near,ep]
  let v(r:ℝ):E3:=if ‖u r-n‖≤‖u r+n‖ then u r else -(u r)
  have unor(r:ℝ):v r=u r ∨ v r= -(u r):=by dsimp [v];split <;> simp_all
  have distv(r:ℝ):‖v r-n‖=coreNormalDistance (u r) n:=by
    dsimp [v,coreNormalDistance]
    split_ifs with better
    · rw [min_eq_left better]
    · rw [min_eq_right (le_of_not_ge better),show -u r-n= -(u r+n) by abel,norm_neg]
  have conv:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 n):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    simpa only [dist_eq_norm,distv] using tilt ε ep
  have un:∀r,‖v r‖=1:=by intro r;rcases unor r with h|h <;> simp only [h,norm_neg,sample.1]
  have tests(R ε:ℝ)(ep:0<ε):∀ᶠ r in 𝓝[>] (0:ℝ),OriginalCentralPlaneMaterialTest X N r (v r) R ε:=by
    filter_upwards [sample.2 R ε ep] with r hr
    rcases unor r with h|h
    · rwa [h]
    · rw [h];intro x norm orth
      rw [inner_neg_right,neg_eq_zero] at orth
      obtain ⟨w,close,pole⟩:=hr x norm orth
      exact ⟨w,close,by simpa only [sub_neg_eq_add,←sub_eq_add_neg,or_comm] using pole⟩
  refine ⟨n,mem_sphere_zero_iff_norm.mp mem,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [tilt ε ep] with r hr
    have nn:0≤coreNormalDistance (u r) n:=le_min (norm_nonneg _) (norm_nonneg _)
    simpa only [dist_zero_right,Real.norm_of_nonneg nn] using hr
  · intro x level ρ ε rp ep
    have H:=a_limit_of_increasingly_accurately_sampled_moving_spatial_planes_is_witnessed_in_every_position_and_normal_window_of_the_fixed_limiting_plane X N un conv tests x level rp ep
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp H
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.narrower_and_narrower_tail_cones_for_true_material_plane_samples_yield_one_fixed_unit_direction_sampled_in_position_and_normal_at_every_original_scale
