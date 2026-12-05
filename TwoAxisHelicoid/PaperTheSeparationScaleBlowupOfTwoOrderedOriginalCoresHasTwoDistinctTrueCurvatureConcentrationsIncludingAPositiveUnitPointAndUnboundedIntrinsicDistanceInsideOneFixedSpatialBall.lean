import TwoAxisHelicoid.PaperTwoNearbyRemoteOriginalCurvatureMarksBelongToOneExpandingTrueEmbeddedDiskInTheirSeparationUnitsAndAreJoinedInOneFixedNormalizedSpatialBall
import TwoAxisHelicoid.PaperEveryFirstMergerHasTwoActualOrderedControlledCoresAtVanishingIntrinsicDistanceFromItsOppositeSpiralWithGenuinePositiveNormalHeightGainDominatingBothCurvatureLengths
set_option maxHeartbeats 700000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- At the actual mutual-separation scale both marks exhibit diverging
principal curvature. Their normalized intrinsic distance diverges, while
a single fixed spatial ball connects them inside expanding actual disks. -/
theorem the_separation_zoom_of_ordered_original_cores_has_two_genuine_curvature_concentrations_with_a_positive_unit_endpoint_at_unbounded_intrinsic_distance_inside_a_single_bounded_spatial_component:
    ∃P>0,∀(s:PaperSurface){l:Ultrafilter ℕ}{a e K:ℕ→ℝ}{lo hi:ℕ→s.carrier}{w n:E3}{A γ:ℝ},0<A→‖w‖=1→
    (∀i,0<a i)→Tendsto a (l:Filter ℕ) (𝓝 0)→Tendsto e (l:Filter ℕ) (𝓝 0)→Tendsto K (l:Filter ℕ) atTop→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let d:=fun i (x q:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    let t:=fun i=>dist (X i (hi i)) (X i (lo i))
    let Y:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • s.position q-a i • s.position (lo i))
    (∀ᶠ i in (l:Filter ℕ),0<e i ∧ 0<K i ∧ K i*e i<d i (lo i) (hi i) ∧
      dist (X i (lo i)) w≤A*e i ∧ dist (X i (hi i)) w≤A*e i ∧ γ*t i< inner ℝ (X i (hi i)-X i (lo i)) n ∧
      K i≤t i*κ i (lo i) ∧ K i≤t i*κ i (hi i))→
    ∃v:E3,‖v‖=1 ∧ γ≤ inner ℝ v n ∧ Tendsto (fun i=>coordinateToEuclidean (Y i (hi i))) (l:Filter ℕ) (𝓝 v) ∧
      Tendsto t (l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>d i (lo i) (hi i)/t i) (l:Filter ℕ) atTop ∧
      Tendsto (fun i=>surfaceCurvatureScale (Y i) (lo i)) (l:Filter ℕ) atTop ∧ Tendsto (fun i=>surfaceCurvatureScale (Y i) (hi i)) (l:Filter ℕ) atTop ∧
      ∀ᶠ i in (l:Filter ℕ),0<t i ∧ Y i (lo i)=0 ∧ ‖coordinateToEuclidean (Y i (hi i))‖=1 ∧
        ∃r>1/(10*t i),∃V:Set s.carrier,lo i∈V ∧ hi i∈V ∧ ThinSlabVerticalDisk s.carrier (Y i) V r 2 ∧
        ∃β:Path (lo i) (hi i),∀u:unitInterval,β u∈V ∧ ‖coordinateToEuclidean (Y i (β u))‖<P := by
  obtain ⟨P,pp,build⟩:=two_nearby_remote_material_marks_of_large_separation_times_curvature_share_one_expanding_disk_and_admit_a_path_in_a_fixed_ball_in_their_separation_units
  refine ⟨P,pp,?_⟩
  intro s l a e K lo hi w n A γ Ap wu ap az ez grow X κ d t Y info
  obtain ⟨B,_,disks⟩:=build s
  have sz:∀ᶠ i in (l:Filter ℕ),0<t i:=by
    filter_upwards [info] with i data
    have bound:K i≤t i*κ i (lo i):=data.2.2.2.2.2.2.1
    exact pos_of_mul_pos_left (data.2.1.trans_le bound) (surfaceCurvatureScale_nonnegative _ _)
  have upper:∀ᶠ i in (l:Filter ℕ),t i≤(2*A)*e i:=info.mono (fun i h=>by
    change dist (X i (hi i)) (X i (lo i))≤(2*A)*e i
    nlinarith only [dist_triangle_right (X i (hi i)) (X i (lo i)) w,h.2.2.2.1,h.2.2.2.2.1])
  have tz:Tendsto t (l:Filter ℕ) (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ez.const_mul (2*A)) (Filter.Eventually.of_forall (fun _=>dist_nonneg)) upper
  have scale(i:ℕ)(q:s.carrier):coordinateToEuclidean (Y i q)=(t i)⁻¹ • (X i q-X i (lo i)):=by simp only [Y,X,map_smul,map_sub]
  have unit(i:ℕ)(tp:0<t i):‖coordinateToEuclidean (Y i (hi i))‖=1:=by
    rw [scale,norm_smul,Real.norm_of_nonneg (inv_pos.mpr tp).le,←dist_eq_norm]
    exact inv_mul_cancel₀ tp.ne'
  let Z:=fun i=>coordinateToEuclidean (Y i (hi i))
  let F:=sphere (0:E3) 1 ∩ {x:E3|γ≤ inner ℝ x n}
  have compact:IsCompact F:=(isCompact_sphere 0 1).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have hits:∀ᶠ i in (l:Filter ℕ),Z i∈F:=by
    filter_upwards [info,sz] with i h tp
    refine ⟨mem_sphere.mpr (by rw [dist_zero_right];exact unit i tp),?_⟩
    change γ≤ inner ℝ (coordinateToEuclidean (Y i (hi i))) n
    rw [scale,real_inner_smul_left,←div_eq_inv_mul,le_div_iff₀ tp]
    exact h.2.2.2.2.2.1.le
  obtain ⟨v,mem,limit⟩:=compact.ultrafilter_le_nhds' (l.map Z) hits
  have factor:0<(2*A)⁻¹:=inv_pos.mpr (by positivity)
  have diam:Tendsto (fun i=>d i (lo i) (hi i)/t i) (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ (grow.const_mul_atTop factor)
    filter_upwards [sz,info,upper] with i tp data bound
    rw [le_div_iff₀ tp]
    have move:=mul_le_mul_of_nonneg_left bound (mul_nonneg factor.le data.2.1.le)
    have eq:((2*A)⁻¹*K i)*((2*A)*e i)=K i*e i:=by field_simp
    exact move.trans (eq.le.trans data.2.2.1.le)
  have cur(i:ℕ)(q:s.carrier)(tp:0<t i):surfaceCurvatureScale (Y i) q=t i*κ i q:=by
    have eq:=paper_recentered_dilation_curvature s (ap i) (inv_pos.mpr tp) (X i (lo i)) q
    change surfaceCurvatureScale (fun y=>(t i)⁻¹ • (a i • s.position y-surfaceCartesianEquiv (X i (lo i)))) q=κ i q/(t i)⁻¹ at eq
    simpa only [Y,X,map_smul,show surfaceCartesianEquiv (coordinateToEuclidean (s.position (lo i)))=s.position (lo i) from rfl,div_eq_mul_inv,inv_inv,mul_comm (t i)] using eq
  have cv (q:ℕ→s.carrier)(more:∀ᶠ i in (l:Filter ℕ),K i≤t i*κ i (q i)):Tendsto (fun i=>surfaceCurvatureScale (Y i) (q i)) (l:Filter ℕ) atTop:=by
    apply tendsto_atTop_mono' _ _ grow
    filter_upwards [more,sz] with i seen tp
    rwa [cur i _ tp]
  have nlo:Tendsto (fun i=>dist (X i (lo i)) w) (l:Filter ℕ) (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ez.const_mul A) (Filter.Eventually.of_forall (fun _=>dist_nonneg)) (info.mono (fun _ f=>f.2.2.2.1))
  have atLo:Tendsto (fun i=>X i (lo i)) (l:Filter ℕ) (𝓝 w):=Metric.tendsto_nhds.mpr (fun ε ep=>nlo.eventually_lt_const ep)
  have nl:Tendsto (fun i=>‖X i (lo i)‖) (l:Filter ℕ) (𝓝 1):=by simpa only [wu] using atLo.norm
  have bz:Tendsto (fun i=>a i*B) (l:Filter ℕ) (𝓝 0):=by simpa only [zero_mul] using az.mul_const B
  have pz:Tendsto (fun i=>P*t i) (l:Filter ℕ) (𝓝 0):=by simpa only [mul_zero] using tz.const_mul P
  refine ⟨v,by simpa only [mem_sphere,dist_zero_right] using mem.1,mem.2,limit,tz,diam,cv lo (info.mono (fun _ f=>f.2.2.2.2.2.2.1)),cv hi (info.mono (fun _ f=>f.2.2.2.2.2.2.2)),?_⟩
  filter_upwards [info,sz,bz.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),pz.eventually_lt_const (show (0:ℝ)<1/5 by norm_num),nl.eventually_const_lt (show (1:ℝ)/2<1 by norm_num),grow.eventually_ge_atTop 1] with i facts tp cost small near big
  have far:a i*B+1/4≤‖X i (lo i)‖:=by linarith only [cost,near]
  obtain ⟨R,size,V,pin,qin,disk,arc⟩:=disks (ap i) (lo i) (hi i) tp far small (big.trans facts.2.2.2.2.2.2.1)
  refine ⟨tp,by simp only [Y,sub_self,smul_zero],unit i tp,R/(2*t i),?_,V,pin,qin,disk,arc⟩
  apply (div_lt_div_iff₀ (by positivity : 0<10*t i) (by positivity : 0<2*t i)).mpr
  nlinarith only [mul_lt_mul_of_pos_right size.1 tp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_separation_zoom_of_ordered_original_cores_has_two_genuine_curvature_concentrations_with_a_positive_unit_endpoint_at_unbounded_intrinsic_distance_inside_a_single_bounded_spatial_component
