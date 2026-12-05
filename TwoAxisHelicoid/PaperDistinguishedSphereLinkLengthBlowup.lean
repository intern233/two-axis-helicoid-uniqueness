import TwoAxisHelicoid.PaperOriginalBoundedLengthPathsRetainIdealAngle
import TwoAxisHelicoid.PaperOpenBallComponentFrontierRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Function Filter Topology
open scoped Topology ContDiff Manifold ENNReal NNReal unitInterval
/-- Along a blowdown with regular nonzero shells, every traversal of
the distinguished spherical material link has divergent normalized physical
length whenever that link meets each ideal radial ray. The sphere radius
may be chosen anywhere in a fixed positive blowdown band. -/
theorem distinguished_ball_links_reading_ideal_angles_have_divergent_length
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Filter ℕ} (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0))
    (regular:∀x:E3,x≠0→∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in l,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (corePoint:s.carrier) {B₀:ℝ} (Bp:0<B₀)
    (reads:∀b:ℝ,B₀≤b→∀u:ℂ,‖u‖=r→∃p∈frontier (connectedComponentIn
      ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 b) corePoint),∃v:ℝ,1<v ∧ d (j p)=v • u)
    (B:ℝ≥0):∀ᶠ i in l,∀b:ℝ,(1:ℝ)/2≤a i*b→a i*b≤2→∀γ:C(unitInterval,s.carrier),
      range γ=frontier (connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 b) corePoint) →
      (B:ℝ≥0∞)<eVariationOn ((fun p:s.carrier=>a i • coordinateToEuclidean (s.position p)) ∘ γ) univ:=by
  let X:=coordinateToEuclidean ∘ s.position
  have cx:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  let K:Set E3:={x|1/2≤‖x‖ ∧ ‖x‖≤2}
  have ck:IsCompact K:=(isCompact_closedBall (0:E3) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun x hx=>mem_closedBall_zero_iff.mpr hx.2)
  have nz(x:E3)(hx:x∈K):x≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)
  have small:=original_rectifiable_paths_in_compact_regular_region_keep_ideal_angle s hs j jp normal hS d hd core rp target lim pos shr ck nz
    (fun x hx=>regular x (nz x hx)) B rp
  let _ :LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  filter_upwards [small,shr.eventually_lt_const (one_div_pos.mpr (mul_pos (by norm_num:0<(2:ℝ)) Bp))] with i short ai
  intro b lo hi γ trace
  have big:B₀≤b:=by
    by_contra! lt
    have w:a i*(2*B₀)<1:=(lt_div_iff₀ (by positivity)).mp ai
    nlinarith [mul_lt_mul_of_pos_left lt (pos i)]
  have inK(t:unitInterval):a i • coordinateToEuclidean (s.position (γ t))∈K:=by
    have fr:γ t∈frontier (connectedComponentIn (X ⁻¹' ball 0 b) corePoint):=trace ▸ mem_range_self t
    have eq:=open_physical_ball_component_frontier_radius X cx corePoint b fr
    change 1/2≤‖a i • X (γ t)‖ ∧ ‖a i • X (γ t)‖≤2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos i),eq]
    exact ⟨lo,hi⟩
  have rnorm:‖(r:ℂ)‖=r:=by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨p,cp,v,vp,angle⟩:=reads b big (r:ℂ) rnorm
  obtain ⟨q,cq,w,wp,other⟩:=reads b big (-(r:ℂ)) (by simpa only [norm_neg] using rnorm)
  obtain ⟨t,ht⟩:=trace.symm ▸ cp
  obtain ⟨z,hz⟩:=trace.symm ▸ cq
  apply lt_of_not_ge
  intro length
  have close:=short γ length inK t z
  rw [ht,hz,angle,other,dist_eq_norm,smul_neg,sub_neg_eq_add,←add_smul,norm_smul,rnorm,Real.norm_eq_abs,abs_of_pos (by linarith : 0<v+w)] at close
  nlinarith [mul_pos (by linarith:0<v+w-1) rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinguished_ball_links_reading_ideal_angles_have_divergent_length
