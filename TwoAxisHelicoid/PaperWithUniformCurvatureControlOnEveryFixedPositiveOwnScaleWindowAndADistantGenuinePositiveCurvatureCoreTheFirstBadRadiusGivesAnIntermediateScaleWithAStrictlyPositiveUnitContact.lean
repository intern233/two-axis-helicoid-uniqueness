import TwoAxisHelicoid.PaperTheFirstPositiveSideMaterialRadiusWhereTheDistanceCurvatureProductReachesAGivenThresholdIsAttainedAndItsEntireOpenInnerHalfBallObeysTheComplementaryPointwiseBound
import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Start with uniform bounds in every fixed curvature window of the lower
mark. The first scale violating a larger threshold diverges in those
units, but vanishes on the parent scale. The true equatorial cone forces
the touching mark strictly into the intended positive halfspace. -/
theorem finite_positive_halfspace_control_at_a_core_and_a_distant_positive_curvature_mark_produce_a_first_crossing_scale_far_above_the_core_length_with_a_strictly_positive_unit_contact (s:PaperSurface){l:Ultrafilter ℕ}{a:ℕ→ℝ}(ap:∀i,0<a i)
    (p q:ℕ→s.carrier)(n:E3){C γ:ℝ}(cp:0<C)(gp:0<γ):
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    Tendsto (fun i=>d i (q i)) (l:Filter ℕ) (𝓝 0)→(∀ᶠ i in (l:Filter ℕ),0≤h i (q i))→
    Tendsto (fun i=>d i (q i)*κ i (q i)) (l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,0≤h i v→d i v*κ i (p i)≤K→d i v*κ i v≤C)→
    (∃J>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,J≤d i v*κ i (p i)→d i v<r→|h i v|≤γ*d i v→γ*d i v*κ i v<1)→
    let H:=C+2+γ⁻¹
    ∃z:ℕ→s.carrier,
    let t:=fun i=>d i (z i)
    let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-X i (p i))
    ∃v:E3,‖v‖=1 ∧ γ≤ inner ℝ v n ∧ Tendsto (fun i=>Z i (z i)) (l:Filter ℕ) (𝓝 v) ∧
      Tendsto t (l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>t i*κ i (p i)) (l:Filter ℕ) atTop ∧
      ∀ᶠ i in (l:Filter ℕ),0<t i ∧ t i≤d i (q i) ∧ γ*t i<h i (z i) ∧ H≤t i*κ i (z i) ∧
        (∀v:s.carrier,0≤h i v→d i v<t i→d i v*κ i v<H) ∧
        (H=t i*κ i (z i) ∨ IsLocalMin (d i) (z i)) := by
  classical
  intro X κ d h shrink above high fine cone H
  have hp:C<H:=by dsimp only [H];linarith only [inv_pos.mpr gp]
  let req:=fun (i:ℕ)(z:s.carrier)=>0<d i z ∧ d i z≤d i (q i) ∧ 0≤h i z ∧ H≤d i z*κ i z ∧
    (∀v:s.carrier,0≤h i v→d i v<d i z→d i v*κ i v<H) ∧ (0<h i z→H=d i z*κ i z ∨ IsLocalMin (d i) z)
  have existsMark:∀ᶠ i in (l:Filter ℕ),∃z,req i z:=by
    filter_upwards [above,high.eventually_ge_atTop H] with i side product
    have proper:IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
    have cur(v:s.carrier):κ i v=surfaceCurvatureScale s.position v/a i:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
    have ct:Continuous (κ i):=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
    exact the_first_positive_halfspace_radius_where_the_true_distance_times_curvature_reaches_a_threshold_is_attained_and_bounds_every_inner_original_material_point (X i) proper (κ i) ct (p i) (q i) n (cp.trans hp) side product
  let z:=fun i=>if yes:∃q,req i q then yes.choose else p i
  have ok:∀ᶠ i in (l:Filter ℕ),req i (z i):=existsMark.mono (fun i h=>by dsimp only [z];split <;> rename_i eq;exact eq.choose_spec;exact False.elim (eq h))
  let t:=fun i=>d i (z i)
  let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-X i (p i))
  have tz:Tendsto t (l:Filter ℕ) (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds shrink (ok.mono (fun _ f=>f.1.le)) (ok.mono (fun _ f=>f.2.1))
  have large:Tendsto (fun i=>t i*κ i (p i)) (l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro b
    let K:=max b 1
    have pos:0<K:=zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [ok,fine K pos] with i info bounds
    apply (le_max_left b 1).trans
    apply le_of_not_gt
    intro small
    exact hp.not_ge (info.2.2.2.1.trans (bounds _ info.2.2.1 small.le))
  obtain ⟨J,_,r,rp,forbidden⟩:=cone
  have signed:∀ᶠ i in (l:Filter ℕ),γ*t i<h i (z i):=by
    filter_upwards [ok,forbidden,large.eventually_ge_atTop J,tz.eventually_lt_const rp] with i info bound innerScale outer
    apply lt_of_not_ge
    intro low
    have no:=bound (z i) innerScale outer (by rw [abs_of_nonneg info.2.2.1];exact low)
    have upper:=mul_le_mul_of_nonneg_left info.2.2.2.1 gp.le
    have eq:γ*H=γ*(C+2)+1:=by dsimp only [H];rw [mul_add,mul_inv_cancel₀ gp.ne']
    nlinarith only [no,upper,eq,mul_pos gp cp,gp]
  let S:=sphere (0:E3) 1 ∩ {v:E3|γ≤ inner ℝ v n}
  have compact:IsCompact S:=(isCompact_sphere 0 1).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have inS:∀ᶠ i in (l:Filter ℕ),Z i (z i)∈S:=by
    filter_upwards [ok,signed] with i f sgn
    refine ⟨mem_sphere.mpr ?_,?_⟩
    · rw [dist_zero_right,show Z i (z i)=(t i)⁻¹ • (X i (z i)-X i (p i)) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr f.1).le,←dist_eq_norm]
      exact inv_mul_cancel₀ f.1.ne'
    · change γ≤ inner ℝ ((t i)⁻¹ • _) n
      rw [real_inner_smul_left,←div_eq_inv_mul,le_div_iff₀ f.1]
      exact sgn.le
  obtain ⟨v,mem,limit⟩:=compact.ultrafilter_le_nhds' (l.map (fun i=>Z i (z i))) inS
  refine ⟨z,v,by simpa only [mem_sphere,dist_zero_right] using mem.1,mem.2,limit,tz,large,?_⟩
  filter_upwards [ok,signed] with i f sign
  exact ⟨f.1,f.2.1,sign,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2 ((mul_pos gp f.1).trans sign)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_positive_halfspace_control_at_a_core_and_a_distant_positive_curvature_mark_produce_a_first_crossing_scale_far_above_the_core_length_with_a_strictly_positive_unit_contact
