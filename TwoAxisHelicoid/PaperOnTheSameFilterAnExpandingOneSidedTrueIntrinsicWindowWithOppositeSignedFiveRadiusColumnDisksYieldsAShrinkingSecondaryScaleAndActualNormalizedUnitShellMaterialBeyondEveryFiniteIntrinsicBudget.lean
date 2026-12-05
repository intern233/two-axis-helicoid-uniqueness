import TwoAxisHelicoid.PaperAUniformPositiveIntervalOfEventualColumnWindowsHasASingleShrinkingSameFilterRadiusPreservingEveryChosenWindowWithVanishingRelativeCenterErrorAndDivergentRelativeCurvature
import TwoAxisHelicoid.PaperEveryNonSimpleOriginalColumnForcesOppositeSignedShellExcursionsTogetherInOneGenuineSubdiskContainedInTheFiveRadiusBallAroundTheColumnAndContainingEverySpecifiedSufficientlyCloseSeed
import TwoAxisHelicoid.PaperAtEveryFirstMergerItsDesignatedOneSidedMacroscopicSpiralCoreHasSimpleCompleteReturnRankOrEachSmallFixedShellContainsPositiveHeightMaterialOutsideItsEntireExpandingIntrinsicWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric Complex InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology RealInnerProductSpace ENNReal
theorem the_same_filter_of_an_expanding_one_sided_original_intrinsic_window_with_five_radius_material_disks_has_a_shrinking_secondary_scale_with_a_real_positive_height_shell_point_joined_to_its_high_curvature_core_inside_the_fixed_five_ball_but_beyond_its_whole_intrinsic_window
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i){l:Filter ℕ}(finer:l≤atTop)(shr:Tendsto a l (𝓝 0))
    (p:ℕ→s.carrier)(S k:ℕ→ℝ)(grow:Tendsto S l atTop)(curv:Tendsto k l atTop)
    {w n:E3}(wl:inner ℝ w n=0){d:ℝ}(dp:0<d):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    Tendsto (fun i=>X i (p i)) l (𝓝 w) →
    (∀ᶠ i in l,∀q:s.carrier,(HasShortPhysicalPath (X i) (p i) q (S i) ∨ riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)) → inner ℝ (X i q) n<(S i)⁻¹) →
    (∀v∈Ioc (0:ℝ) d,∀ᶠ i in l,∃D:Set s.carrier,IsOpen D ∧ IsPathConnected D ∧ p i∈D ∧ MapsTo (X i) D (ball w (5*v)) ∧
      (∃K:closedBall (0:ℂ) 1≃ₜclosure D,∀u:closedBall (0:ℂ) 1,u.val∈ball (0:ℂ) 1 ↔ (K u).val∈D) ∧
      ∃q∈D,dist (X i q) w∈Ioo (7*v/4) (15*v/8) ∧ otherHalfLemmaBHMax v/8 < inner ℝ (X i q) n) →
    ∃(r:ℕ→ℝ)(q:ℕ→s.carrier),(∀i,r i∈Ioc (0:ℝ) d) ∧ Tendsto r l (𝓝 0) ∧
      Tendsto (fun i=>a i/r i) l (𝓝 0) ∧ Tendsto (fun i=>k i*r i) l atTop ∧
      Tendsto (fun i=>dist (X i (p i)) w/r i) l (𝓝 0) ∧ Tendsto (fun i=>(S i)⁻¹/r i) l (𝓝 0) ∧
      let Z:=fun i (x:s.carrier)=>(r i)⁻¹ • (X i x-w)
      ∀ᶠ i in l,∃D:Set s.carrier,IsOpen D ∧ IsPathConnected D ∧ p i∈D ∧ q i∈D ∧ MapsTo (Z i) D (ball 0 5) ∧
        (∃K:closedBall (0:ℂ) 1≃ₜclosure D,∀u:closedBall (0:ℂ) 1,u.val∈ball (0:ℂ) 1 ↔ (K u).val∈D) ∧
        (∃γ:Path (p i) (q i),∀t:unitInterval,γ t∈D) ∧ ‖Z i (q i)‖∈Ioo (7/4:ℝ) (15/8) ∧
        otherHalfLemmaBHMax 1/8 < inner ℝ (Z i (q i)) n ∧ ¬HasShortPhysicalPath (X i) (p i) (q i) (S i) ∧
        ENNReal.ofReal (S i/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) (q i):=by
  classical
  intro X atw top windows
  let E:=fun i=>a i+dist (X i (p i)) w+(S i)⁻¹
  have Dzero:Tendsto (fun i=>dist (X i (p i)) w) l (𝓝 0):=by simpa only [dist_self] using atw.dist (tendsto_const_nhds (x:=w))
  have Izero:Tendsto (fun i=>(S i)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp grow
  have small:Tendsto E l (𝓝 0):=by simpa only [E,zero_add] using (shr.add Dzero).add Izero
  have pos:∀ᶠ i in l,0<S i:=grow.eventually_gt_atTop 0
  have nn:∀ᶠ i in l,0≤E i:=pos.mono (fun i h=>add_nonneg (add_nonneg (ap i).le dist_nonneg) (inv_pos.mpr h).le)
  let P:=fun (v:ℝ)(i:ℕ)(q:s.carrier)=>∃D:Set s.carrier,IsOpen D ∧ IsPathConnected D ∧ p i∈D ∧ q∈D ∧ MapsTo (X i) D (ball w (5*v)) ∧
      (∃K:closedBall (0:ℂ) 1≃ₜclosure D,∀u:closedBall (0:ℂ) 1,u.val∈ball (0:ℂ) 1 ↔ (K u).val∈D) ∧
      dist (X i q) w∈Ioo (7*v/4) (15*v/8) ∧ otherHalfLemmaBHMax v/8 < inner ℝ (X i q) n ∧
      ¬HasShortPhysicalPath (X i) (p i) q (S i) ∧ ENNReal.ofReal (S i/a i)≤riemannianEDistOf s.physicalInducedMetric (p i) q
  have test(v:ℝ)(vr:v∈Ioc (0:ℝ) d):∀ᶠ i in l,∃q,P v i q:=by
    filter_upwards [windows v vr,top,Izero.eventually_lt_const (div_pos (otherHalfLemmaBHMax_pos vr.1) (by norm_num:0<(8:ℝ)))] with i ⟨D,op,conn,pD,map,disk,q,qD,rad,cap⟩ ceil low
    have bad:¬(HasShortPhysicalPath (X i) (p i) q (S i) ∨ riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)):=fun h=>(ceil q h).not_ge (low.trans cap).le
    exact ⟨q,D,op,conn,pD,qD,map,disk,rad,cap,fun h=>bad (Or.inl h),le_of_not_gt (fun h=>bad (Or.inr h))⟩
  obtain ⟨r,rp,rz,err,kbig,good⟩:=a_family_of_eventual_windows_at_every_fixed_small_radius_has_a_same_filter_diagonal_of_shrinking_radii_with_vanishing_relative_errors_divergent_relative_curvature_and_genuine_eventual_window_control finer dp (fun v i=>∃q,P v i q) test nn small curv
  let q:=fun i=>if h:∃q,P (r i) i q then h.choose else p i
  have ok:∀ᶠ i in l,P (r i) i (q i):=good.mono (fun i h=>by simpa only [q,dite_eq_left h] using h.choose_spec)
  have ma:∀ᶠ i in l,a i≤E i ∧ dist (X i (p i)) w≤E i ∧ (S i)⁻¹≤E i:=by
    filter_upwards [pos] with i h
    have v:=inv_pos.mpr h
    dsimp only [E]
    have dx:0≤dist (X i (p i)) w:=dist_nonneg
    exact ⟨by linarith only [v,dx],by linarith only [v,ap i],by linarith only [ap i,dx]⟩
  have squeeze(f:ℕ→ℝ)(fn:∀ᶠ i in l,0≤f i)(le:∀ᶠ i in l,f i≤E i):Tendsto (fun i=>f i/r i) l (𝓝 0):=
    squeeze_zero' (fn.mono (fun i h=>div_nonneg h (rp i).1.le)) (le.mono (fun i h=>div_le_div_of_nonneg_right h (rp i).1.le)) err
  refine ⟨r,q,rp,rz,squeeze _ (Eventually.of_forall fun i=>(ap i).le) (ma.mono fun _ h=>h.1),kbig,squeeze _ (Eventually.of_forall fun _=>dist_nonneg) (ma.mono fun _ h=>h.2.1),squeeze _ (pos.mono fun _ h=>(inv_pos.mpr h).le) (ma.mono fun _ h=>h.2.2),?_⟩
  intro Z
  filter_upwards [ok] with i ⟨D,op,conn,pD,qD,map,disk,rad,cap,path,sep⟩
  have ns(x:s.carrier):‖Z i x‖=dist (X i x) w/r i:=by
    change ‖(r i)⁻¹ • (X i x-w)‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (rp i).1).le,←dist_eq_norm,div_eq_inv_mul]
  have hs:inner ℝ (Z i (q i)) n=inner ℝ (X i (q i)) n/r i:=by
    change inner ℝ ((r i)⁻¹ • (X i (q i)-w)) n=_
    rw [real_inner_smul_left,inner_sub_left,wl,sub_zero,div_eq_inv_mul]
  have coeff:otherHalfLemmaBHMax (r i)/8=(otherHalfLemmaBHMax 1/8)*r i:=by unfold otherHalfLemmaBHMax otherHalfLemmaBRg otherHalfLemmaBRs;ring
  refine ⟨D,op,conn,pD,qD,?_,disk,conn.joinedIn _ pD _ qD,?_,?_,path,sep⟩
  · intro x hx;apply mem_ball_zero_iff.mpr
    rw [ns];exact (div_lt_iff₀ (rp i).1).mpr (mem_ball.mp (map hx))
  · rw [ns]
    exact ⟨(lt_div_iff₀ (rp i).1).mpr (by linarith only [rad.1]),(div_lt_iff₀ (rp i).1).mpr (by linarith only [rad.2])⟩
  · rw [hs];exact (lt_div_iff₀ (rp i).1).mpr (coeff ▸ cap)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_filter_of_an_expanding_one_sided_original_intrinsic_window_with_five_radius_material_disks_has_a_shrinking_secondary_scale_with_a_real_positive_height_shell_point_joined_to_its_high_curvature_core_inside_the_fixed_five_ball_but_beyond_its_whole_intrinsic_window
