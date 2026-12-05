import TwoAxisHelicoid.PaperAnyTruePositiveSpatialOwnWindowFailureAtAnUpperVariationalMacroscopicSpiralCoreOccursOnASheetEscapingEveryFixedGenuineIntrinsicOwnScaleWindow
import TwoAxisHelicoid.PaperEveryChosenGrowingControlOriginalCurvatureCoreAtANonzeroFlatLevelOfTheFirstMergerHasAUniformTrueEquatorialConeEstimateInItsOwnCurvatureUnitsOnTheSameFilter
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The same optimal spiral core gives either the positive first-crossing
input on every fixed spatial window or an actual sequence in one bounded
curvature-scale spatial window at unbounded true intrinsic distance. -/
theorem every_first_merger_has_an_upper_variational_spiral_core_with_one_positive_halfspace_reciprocal_curvature_threshold_on_all_intrinsic_windows_and_with_spatial_failures_only_on_genuinely_intrinsically_escaping_sheets:
    ∃γ>0,∃A>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3},IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
    ∃p:ℕ→s.carrier,
    let d:=fun i (u:s.carrier)=>dist (X i u) (X i (p i))
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-X i (p i)) n
    let c:=fun i=>κ i (p i)
    Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto c (D.l:Filter ℕ) atTop ∧
    (∃σ L E:ℝ,0<σ ∧ 0<L ∧ 1≤E ∧ ∀ᶠ i in (D.l:Filter ℕ),Nonempty (OppositelyOrientedOriginalInterleavingSheets s ν (a i) (p i) (E/c i) L 24 σ)) ∧
    (∀K>0,∀δ>0,∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,HasShortPhysicalPath (X i) (p i) q (K/c i)→(h i q+(A-δ)/c i)*κ i q≤A) ∧
    (∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u ((A/4)/c i)→κ i u≤2*c i) ∧
    (∃J>0,∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,J≤d i u*c i→d i u<r→|h i u|≤γ*d i u→γ*d i u*κ i u<1) ∧
    ∃C>0,(∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→d i u*κ i u≤C) ∧
      ((∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,0≤h i u→d i u*c i≤K→d i u*κ i u≤C) ∨
        ∃K>0,∃q:ℕ→s.carrier,(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i) ∧ d i (q i)*c i≤K ∧ C<d i (q i)*κ i (q i)) ∧
          ∀M>0,∀ᶠ i in (D.l:Filter ℕ),¬HasShortPhysicalPath (X i) (p i) (q i) (M/c i)) := by
  obtain ⟨γ,gp,angles⟩:=all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale
  obtain ⟨τ,tp,raw⟩:=angles 24 (by norm_num)
  obtain ⟨A,Ap,find⟩:=every_first_merger_has_remote_upper_height_variational_cores_with_actual_macroscopic_interleaving_spirals_and_one_uniform_positive_height_curvature_product_bound_on_all_finite_intrinsic_windows (m:=24) (by norm_num) tp
  refine ⟨γ,gp,A,Ap,?_⟩
  intro s core a D m flat ν normal X κ
  obtain ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,⟨σ,L,E,sp,sm,lp,e₁,graphs⟩,affine,localBound,full⟩:=find D flat normal
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  let d:=fun i (u:s.carrier)=>dist (X i u) (X i (p i))
  let h:=fun i (u:s.carrier)=>inner ℝ (X i u-X i (p i)) n
  let c:=fun i=>κ i (p i)
  obtain ⟨J,jp,r,rp,event⟩:=raw s normal D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside nz wh cn lp sp sm
  have jp':0<J*E:=mul_pos jp (zero_lt_one.trans_le e₁)
  have cone:∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,J*E≤d i u*c i→d i u<r→|h i u|≤γ*d i u→γ*d i u*κ i u<1:=by
    filter_upwards [event,graphs,pc.eventually_gt_atTop 0,Metric.tendsto_nhds.mp pw r rp] with i bound ⟨G⟩ cp loc u low high thin
    have radial:J*(E/c i)≤d i u:=by rw [←mul_div_assoc,div_le_iff₀ cp];exact low
    exact bound (p i) loc (div_pos (zero_lt_one.trans_le e₁) cp) G.first u radial high thin
  have side(K:ℝ)(kp:0<K):∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (K/c i)→0≤h i u→κ i u≤2*c i ∧ h i u*κ i u≤A:=by
    filter_upwards [localBound K kp,pc.eventually_gt_atTop 0] with i bounds cp u path above
    have val:h i u=inner ℝ (X i u) n-inner ℝ (X i (p i)) n:=inner_sub_left _ _ _
    have neg:-A/(4*c i)≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Ap.le) (by positivity)
    have same:=val ▸ above
    exact ⟨(bounds u path).1 (neg.trans same),val ▸ (bounds u path).2 same⟩
  refine ⟨n,sg,cn,w,ws,wh,wu,p,pw,pc,⟨σ,L,E,sp,lp,e₁,graphs⟩,?_,full,⟨J*E,jp',r,rp,cone⟩,?_⟩
  · intro K kp δ dp
    simpa only [inner_sub_left] using affine K kp δ dp
  · exact the_true_positive_reciprocal_curvature_test_holds_on_every_short_path_window_at_an_upper_height_variational_spiral_core_and_spatial_failures_escape_all_such_windows s p n Ap gp jp' rp pc side cone
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_first_merger_has_an_upper_variational_spiral_core_with_one_positive_halfspace_reciprocal_curvature_threshold_on_all_intrinsic_windows_and_with_spatial_failures_only_on_genuinely_intrinsically_escaping_sheets
