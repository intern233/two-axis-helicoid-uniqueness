import TwoAxisHelicoid.CompactMinimalBallHull
import TwoAxisHelicoid.PaperGeometricInducedAtlas
import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.RegularGraphCoordinates
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold InnerProductSpace
noncomputable section

/-- A nonconstant first derivative suffices for strict absence of a
norm maximum. The projection of a surface into a plane may have rank
one precisely at a vertical tangent. -/
theorem harmonic_nonzero_derivative_no_local_norm_max {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℂ→E} {z:ℂ}
    (harmonic:HarmonicAt X z) (nz : fderiv ℝ X z≠0) :
    ¬IsLocalMax (fun w => ‖X w‖) z := by
  intro maximum
  let u:=X z
  have scoreH : HarmonicAt (fun w => ⟪u,X w⟫_ℝ) z := harmonic.comp_CLM (innerSL ℝ u)
  have sm : IsLocalMax (fun w => ⟪u,X w⟫_ℝ) z := by
    filter_upwards [maximum] with w h
    change ⟪u,X w⟫_ℝ≤⟪u,u⟫_ℝ
    rw [real_inner_self_eq_norm_sq,pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have score:=harmonic_eventually_constant_at_local_max scoreH sm
  have equal : X=ᶠ[𝓝 z] fun _ => X z := by
    filter_upwards [maximum,score] with w h l
    change ⟪u,X w⟫_ℝ=⟪u,u⟫_ℝ at l
    rw [real_inner_self_eq_norm_sq] at l
    have form:=norm_sub_sq_real u (X w)
    rw [l] at form
    have same : ‖u-X w‖=0 := by
      have sq:=sq_le_sq' (by linarith [norm_nonneg (X w),norm_nonneg u] : -‖u‖≤‖X w‖) (show ‖X w‖≤‖u‖ from h)
      nlinarith [norm_nonneg (u-X w),sq_nonneg ‖u-X w‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp same)).symm
  exact nz (equal.fderiv_eq.trans (fderiv_const_apply _))

/-- Every immersed minimal surface projects with no interior local
radial maximum onto the plane of the two original axes. This does
not need a normal bound or transversality to that plane. -/
theorem raw_plane_radius_no_local_max {M:Set E3} (hM:IsEmbeddedMinimalPuncturedTorus M)
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) (q:M) :
    ¬IsLocalMax (fun x:M => ‖spatialGraphProjection 0 2 (WithLp.ofLp (x:E3))‖) q := by
  obtain ⟨S,hS⟩:=geometric_unit_normal_has_induced_atlas hM normal
  let _:=S
  let _:=hS.1
  let e:=chartAt ℂ q
  let x:=e q
  let W:=fun v:M => WithLp.ofLp (v:E3)
  let Y:=W ∘ e.symm
  let D:=fderiv ℝ Y x
  let P:=spatialGraphProjection 0 2
  have mem : q∈e.source := mem_chart_source ℂ q
  have tar:=e.map_source mem
  have raw:=paper_induced_atlas_harmonic hM hS normal.continuous normal.unit e (chart_mem_atlas ℂ q)
  have hY : HarmonicAt Y x := (raw.2 x tar).1
  have inj : Injective D := (raw.1 x tar).2
  have nz : P.comp D≠0 := by
    intro zero
    let H: ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj 1).comp D
    have vanish (w:ℂ) : P (D w)=0 := by
      have r:=congrArg (fun L:ℂ →L[ℝ] ℂ => L w) zero
      exact r
    have one : Injective H.toLinearMap := by
      intro a b eq
      apply inj
      funext i
      fin_cases i
      · exact congrArg Complex.re ((vanish a).trans (vanish b).symm)
      · exact eq
      · exact congrArg Complex.im ((vanish a).trans (vanish b).symm)
    have dim:=LinearMap.finrank_le_finrank_of_injective one
    norm_num at dim
  have dY : HasFDerivAt Y D x := ((raw.1 x tar).1.differentiableAt (by simp)).hasFDerivAt
  have df := P.hasFDerivAt.comp x dY
  intro maximum
  have htop : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
    simpa only [e.left_inv mem] using (e.symm.continuousAt tar).tendsto
  have reached : IsLocalMax (fun z => ‖P (Y z)‖) x := by
    filter_upwards [htop.eventually maximum] with z ok
    change ‖P (W (e.symm z))‖≤‖P (W (e.symm (e q)))‖
    rw [e.left_inv mem]
    exact ok
  exact harmonic_nonzero_derivative_no_local_norm_max (hY.comp_CLM P)
    (by rw [df.fderiv];exact nz) reached
end
end TwoAxisHelicoid.Paper
