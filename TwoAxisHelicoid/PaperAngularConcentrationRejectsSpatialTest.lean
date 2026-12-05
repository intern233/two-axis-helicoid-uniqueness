import TwoAxisHelicoid.PaperOriginalIdealAngleWeightedStationarity
import TwoAxisHelicoid.PaperOriginalAngularTraceIntegrability
import TwoAxisHelicoid.PaperAngularCutoffHessianInequality
import TwoAxisHelicoid.PaperCompactAwayFromIdealAngularConcentration
import TwoAxisHelicoid.PaperBoundedPhysicalTestHessian
import TwoAxisHelicoid.PaperMeasurableAngularParameterRegions
import TwoAxisHelicoid.PaperScaledCollarConformalPair
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Metric Laplacian
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
/-- A test with two-positive Hessian near a labelled area blowup point cannot
have all its negative two-plane Hessian confined to a compact physical set
disjoint from the same label. The angular window is selected from that
compact separation only, never from a moving material component. -/
theorem original_ideal_angular_concentration_rejects_localized_trace_test
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (pos:∀i,0<a i) (shr:Tendsto a (l:Filter ℕ) (𝓝 0))
    (u:ℂ) (x:E3) (ψ:E3→ℝ) (sm:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (zero:(0:E3)∉tsupport ψ)
    (K:Set E3) (ck:IsCompact K) {U:Set E3} (op:IsOpen U) (xu:x∈U) {c:ℝ} (cp':0<c)
    (high:∀y∈U,∀v w:E3,inner ℝ v w=0→‖v‖=‖w‖→
      c*‖v‖^2≤fderiv ℝ (fderiv ℝ ψ) y v v+fderiv ℝ (fderiv ℝ ψ) y w w)
    (nonneg:∀y∉K,∀v w:E3,inner ℝ v w=0→‖v‖=‖w‖→
      0≤fderiv ℝ (fderiv ℝ ψ) y v v+fderiv ℝ (fderiv ℝ ψ) y w w):
    let T:=fun V:Set ℂ=>{p:s.carrier|j p∈d.source ∧ d (j p)∈V}
    let Z:Set E3:={y|∀V∈𝓝 u,y∈areaConcentrationSet (s.rescaledAreaFrom (T V) a) (l:Filter ℕ)}
    x∈Z→(K∩Z).Nonempty:=by
  intro T Z mass
  by_contra away
  have mono:Monotone T:=fun _ _ inc p hp=>⟨hp.1,inc hp.2⟩
  obtain ⟨V,nv,k,small⟩:=compact_away_from_joint_angular_concentration_has_bounded_marked_mass s a l u T mono ck
    (fun y hy h=>away ⟨y,hy,h⟩)
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp nv
  let η:ContDiffBump u:=⟨δ/4,δ/2,by linarith,by linarith⟩
  let W:=ball u (δ/4)
  let V₀:=ball u δ
  have ow:IsOpen W:=isOpen_ball
  have ov:IsOpen V₀:=isOpen_ball
  have bounds(z:ℂ):0≤η z ∧ η z≤1:=⟨η.nonneg,η.le_one⟩
  have unity(z:ℂ)(hz:z∈W):η z=1:=η.one_of_mem_closedBall (ball_subset_closedBall hz)
  have van(z:ℂ)(hz:z∉V₀):η z=0:=η.zero_of_le_dist (by
    have e:δ≤dist z u:=le_of_not_gt hz
    change δ/2≤dist z u;linarith)
  obtain ⟨b,_,C,Cp,bound,lower⟩:=compact_spatial_test_bounded_with_lower_hessian ψ sm cp
  let total:=b*∫z,|(Δ (η:ℂ→ℝ)) z|
  have stat:=original_ideal_angular_spatial_test_has_scale_independent_action s hs normal hS d hd core target lim pos shr
    ψ sm cp zero b bound η η.contDiff η.hasCompactSupport
  have integ:=original_ideal_angular_spatial_test_is_integrable s hs normal hS d hd core target lim pos shr
    ψ sm cp zero η η.contDiff η.hasCompactSupport
  have large: Tendsto (fun i=>s.rescaledAreaFrom (T W) a i U) (l:Filter ℕ) (𝓝 ⊤):=
    mass W (ball_mem_nhds u (by linarith)) U (op.mem_nhds xu)
  let bound₀:=ENNReal.ofReal ((total+C*k)/c)
  obtain ⟨i,smass,ab,integr,blows⟩:=(small.and (stat.and (integ.and
    (large.eventually (Ioi_mem_nhds (show bound₀<⊤ from ENNReal.ofReal_lt_top)))))).exists
  let X:=fun z:ℂ=>a i • (d.symm z:E3)
  let D:=fun z:ℂ=>‖fderiv ℝ X z 1‖^2
  let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1)+
    fderiv ℝ (fderiv ℝ ψ) (X z) (fderiv ℝ X z I) (fderiv ℝ X z I)
  let E:={z:ℂ|(z∈d.target ∧ z∈W) ∧ X z∈U}
  let B:={z:ℂ|(z∈d.target ∧ z∈V₀) ∧ X z∈K}
  let F:=d.target.indicator (fun z=>η z*H z)
  have xc:ContinuousOn X d.target:= (continuous_subtype_val.continuousOn.comp d.continuousOn_symm (mapsTo_univ _ _)).const_smul (a i)
  have me:MeasurableSet E:=measurable_angular_physical_parameter_region d.open_target xc ow.measurableSet op.measurableSet
  have mb:MeasurableSet B:=measurable_angular_physical_parameter_region d.open_target xc ov.measurableSet ck.isClosed.measurableSet
  have pair:=scaled_original_collar_tangent_pair s hs j jp normal hS d hd (a i)
  have dn(z:ℂ):0≤D z:=sq_nonneg _
  have low:=angular_cutoff_trace_inequality d.target W V₀ U K X D H η dn bounds unity van Cp.le
    (fun z hz zu=>high _ zu _ _ (pair z hz).1 (pair z hz).2)
    (fun z hz zk=>nonneg _ zk _ _ (pair z hz).1 (pair z hz).2)
    (fun z hz=>lower _ _ _ (pair z hz).2)
  have fin:Integrable F volume:=(integrable_indicator_iff d.open_target.measurableSet).mpr integr
  have act:(∫z,F z)≤total:=by
    rw [show (∫z,F z)=∫z in d.target,η z*H z from integral_indicator d.open_target.measurableSet]
    exact (le_abs_self _).trans ab
  have small':(∫⁻z in B,ENNReal.ofReal (D z))≤ENNReal.ofReal (k:ℝ):=by
    rw [←actual_marked_rescaled_area_eq_ideal_parameter_energy s hs j jp normal hS d hd a i (pos i) ov.measurableSet ck.isClosed.measurableSet]
    have e:T V₀⊆T V:=mono sub
    have bound':s.rescaledAreaFrom (T V₀) a i K ≤ s.rescaledAreaFrom (T V) a i K:=
      mul_le_mul_of_nonneg_left (measure_mono (inter_subset_inter_left _ e)) bot_le
    exact (ENNReal.ofReal_natCast k).symm ▸ (bound'.trans smass)
  have conclusion:=angular_trace_controls_localized_energy (μ:=volume) D F
    ((measurable_fderiv_apply_const ℝ X (1:ℂ)).norm.pow_const 2) dn fin me mb cp' Cp.le (Nat.cast_nonneg k) act small' (.of_forall low)
  have first:=actual_marked_rescaled_area_eq_ideal_parameter_energy s hs j jp normal hS d hd a i (pos i) ow.measurableSet op.measurableSet
  exact (not_lt_of_ge (first.trans_le conclusion)) blows
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_ideal_angular_concentration_rejects_localized_trace_test
