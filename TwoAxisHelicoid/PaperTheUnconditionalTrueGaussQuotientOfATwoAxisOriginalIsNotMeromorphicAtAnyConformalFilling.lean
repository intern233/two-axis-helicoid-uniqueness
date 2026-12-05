import TwoAxisHelicoid.PaperTheGenuineSphereValuedGaussMapOfAnyTwoAxisSurfaceCannotExtendAcrossItsTruePuncture
import TwoAxisHelicoid.PaperRawHalfHeightNormalCone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace Complex Bornology
open scoped Topology RealInnerProductSpace OnePoint Manifold ContDiff
/-- In every genuine end coordinate, the measured Weierstrass Gauss
quotient of an original surface containing both axes assumes values on
the equator in every punctured neighborhood. -/
theorem the_original_weierstrass_gauss_quotient_hits_the_unit_circle_arbitrarily_deep
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∃ᶠ z in 𝓝[≠](0:ℂ),‖immersionGaussMap ((fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm) z‖=1:=by
  let _:=S
  let _:=hS.1
  intro E he
  let γ:ℝ→M:=fun t=>⟨coordinateToEuclidean ![0,0,t],az ⟨t,rfl⟩⟩
  have ray:Tendsto γ atTop (cocompact M):=by
    intro V hV
    obtain ⟨K,ck,sub⟩:=mem_cocompact.mp hV
    obtain ⟨B,bd⟩:=(ck.image continuous_subtype_val.norm).bddAbove
    change ∀ᶠ t in atTop,γ t∈V
    filter_upwards [eventually_gt_atTop B] with t ht
    apply sub
    intro inside
    have big:=bd (mem_image_of_mem (fun q:M=>‖(q:E3)‖) inside)
    have coord:(γ t:E3) 2=t:=by simp [γ,coordinateToEuclidean]
    have low:|t|≤‖(γ t:E3)‖:=by simpa only [Real.norm_eq_abs,coord] using PiLp.norm_apply_le (γ t:E3) 2
    linarith only [big,low,ht,le_abs_self t]
  have src:∀ᶠ q in cocompact M,q∈E.coord.source:=by simpa using E.compact_core.compl_mem_cocompact
  have limit:Tendsto E.coord (cocompact M) (𝓝[≠](0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ h=>E.coord_ne_zero h⟩
  intro never
  obtain ⟨t,ts,den⟩:=((ray.eventually src).and ((limit.comp ray).eventually never)).exists
  apply den
  have eq:= (paper_maximal_chart_weierstrass hm hS normal.continuous normal.unit E.coord he
    (E.coord (γ t)) (E.coord.map_source ts)).2
  rw [E.coord.left_inv ts] at eq
  simp only [comp_apply]
  rw [←eq]
  exact (stereoGauss_unit_iff_equator (normal.unit _ (γ t).2)).mpr
    (on_each_true_axial_line_the_actual_oriented_normal_annihilates_its_coordinate normal ax az t).2

/-- The actual `immersionGaussMap` quotient cannot extend meromorphically
across the puncture, even under its finite-valued convention at poles. -/
theorem the_original_weierstrass_gauss_quotient_is_not_meromorphic_at_the_filled_puncture
    {M:Set E3}(hm:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ¬MeromorphicAt (immersionGaussMap ((fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm)) 0:=by
  let _:=S
  let _:=hS.1
  intro E he mer
  let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
  let g:=immersionGaussMap Y
  change MeromorphicAt g 0 at mer
  have often:∃ᶠ z in 𝓝[≠](0:ℂ),‖g z‖=1:=
    the_original_weierstrass_gauss_quotient_hits_the_unit_circle_arbitrarily_deep hm normal hS ax az E he
  have nn:0 ≤ meromorphicOrderAt g 0:=by
    by_contra! neg
    have inf:Tendsto (fun z=>‖g z‖) (𝓝[≠](0:ℂ)) atTop:=tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg neg)
    obtain ⟨z,e,b⟩:=(often.and_eventually (inf.eventually (eventually_gt_atTop (2:ℝ)))).exists
    linarith
  obtain ⟨v,lim⟩:=tendsto_nhds_of_meromorphicOrderAt_nonneg mer nn
  have eu:‖v‖=1:=isClosed_singleton.mem_of_frequently_of_tendsto often lim.norm
  have nz:v≠0:=fun h=>by simp [h] at eu
  have target:∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  apply the_genuine_gauss_sphere_has_no_limit_in_any_actual_puncture_coordinate hm normal ax az E (v:OnePoint ℂ)
  have clim:Tendsto (fun z=>(g z:OnePoint ℂ)) (𝓝[≠](0:ℂ)) (𝓝 (v:OnePoint ℂ)):=OnePoint.continuous_coe.continuousAt.tendsto.comp lim
  apply clim.congr'
  filter_upwards [target,lim.eventually_ne nz] with z hz gn
  have eq:stereoGauss (N (E.coord.symm z))=g z:=(paper_maximal_chart_weierstrass hm hS normal.continuous normal.unit E.coord he z hz).2
  have hp:N (E.coord.symm z)≠e3:=by
    intro e
    rw [e] at eq
    exact gn (by simpa [stereoGauss,e3] using eq.symm)
  change (g z:OnePoint ℂ)=sphereGauss _
  rw [sphereGauss_finite _ hp,eq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_weierstrass_gauss_quotient_hits_the_unit_circle_arbitrarily_deep
#print axioms TwoAxisHelicoid.Paper.the_original_weierstrass_gauss_quotient_is_not_meromorphic_at_the_filled_puncture
