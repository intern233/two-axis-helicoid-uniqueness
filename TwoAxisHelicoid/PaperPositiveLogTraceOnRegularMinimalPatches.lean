import TwoAxisHelicoid.PaperRadialLogTwoPlaneDensity
import TwoAxisHelicoid.PaperSmoothSpatialTestLaplacian
import TwoAxisHelicoid.PaperParabolicMaximumHessian
import TwoAxisHelicoid.PaperActualLeafHeightGaussian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace

theorem smooth_plane_local_maximum_has_nonpositive_laplacian {f:ℂ→ℝ} {z:ℂ}
    (sm:ContDiffAt ℝ ∞ f z) (mx:IsLocalMax f z) : (Δ f) z≤0 := by
  have s2:ContDiffAt ℝ 2 f z:=sm.of_le (by simp)
  have part(v:ℂ):planePartial v (planePartial v f) z≤0:=by
    change fderiv ℝ (fun w=>fderiv ℝ f w v) z v≤0
    rw [parabolic_hessian_apply s2]
    exact parabolic_local_maximum_hessian s2 mx v
  rw [smooth_plane_laplacian_in_two_directions sm]
  exact add_nonpos (part 1) (part I)

/-- A regular conformal harmonic disk rejects a local maximum of the
regularized logarithm minus any linear height. -/
theorem harmonic_conformal_disk_rejects_log_maximum
    (p n:E3) {r ε:ℝ} (rp:0<r) (ep:0<ε) {X:ℂ→E3} {z:ℂ}
    (sm:ContDiffAt ℝ ∞ X z) (harm:HarmonicAt X z)
    (orth:inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0)
    (same:‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (inj:Injective (fderiv ℝ X z)) :
    ¬IsLocalMax (fun w=>ε*physicalRadialLog p r (X w)-(inner ℝ n (X w)-inner ℝ n p)) z := by
  let g:=physicalRadialLog p r ∘ X
  let h:=fun w=>inner ℝ n (X w)-inner ℝ n p
  have sg:ContDiffAt ℝ ∞ g z:=(physicalRadialLog_smooth p rp).contDiffAt.comp z sm
  have hh:HarmonicAt h z:=(harm.comp_CLM (innerSL ℝ n)).sub (harmonicAt_const _)
  have sh:ContDiffAt ℝ ∞ h z:=((innerSL ℝ n).contDiff.contDiffAt.comp z sm).sub contDiffAt_const
  have sg₂:ContDiffAt ℝ 2 g z:=sg.of_le (by simp)
  have sh₂:ContDiffAt ℝ 2 h z:=sh.of_le (by simp)
  have live:0<‖fderiv ℝ X z 1‖:=norm_pos_iff.mpr (fun zero=>one_ne_zero (inj (zero.trans (map_zero _).symm)))
  have strict:(0:ℝ)<(Δ g) z:=by
    change 0 < (Δ (physicalRadialLog p r ∘ X)) z
    rw [smooth_spatial_test_laplacian_on_harmonic_parameter sm harm.2.self_of_nhds (physicalRadialLog_smooth p rp)]
    exact (by positivity : 0<4*r^2/(r^2+‖X z-p‖^2)^2*‖fderiv ℝ X z 1‖^2).trans_le (physicalRadialLog_trace_lower p rp (X z) _ _ orth same)
  intro mx
  have neg:=smooth_plane_local_maximum_has_nonpositive_laplacian ((sg.const_smul ε).sub sh) (show IsLocalMax (ε • g-h) z from mx)
  have sd:ContDiffAt ℝ 2 (ε • g) z:=sg₂.const_smul ε
  change (Δ ((ε • g)-h)) z≤0 at neg
  rw [sd.laplacian_sub sh₂,laplacian_smul ε sg₂,hh.2.self_of_nhds] at neg
  change ε * (Δ g) z - 0 ≤ 0 at neg
  rw [sub_zero] at neg
  exact (not_lt_of_ge neg) (mul_pos ep strict)

theorem BlowdownRegularAtlas.no_log_maximum_on_actual_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x y:E3} (xr:x∈L \ S) (yx:y∈A.leaf x)
    (p n:E3) {r ε:ℝ} (rp:0<r) (ep:0<ε) :
    ¬IsLocalMaxOn (fun q=>ε*physicalRadialLog p r q-(inner ℝ n q-inner ℝ n p)) (closure (A.leaf x)) y := by
  let yr:=A.leaf_subset_regular xr yx
  let P:=A.patches y yr
  let X:=coordinateToEuclidean ∘ P.position
  have inside:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  have sm:ContDiffAt ℝ ∞ X 0:=coordinateToEuclidean.contDiff.contDiffAt.comp 0 (P.analytic 0 inside).contDiffAt
  have har: HarmonicAt X 0:=(P.harmonic 0 inside).comp_CLM coordinateToEuclidean
  have d0: fderiv ℝ X 0=coordinateToEuclidean.comp (fderiv ℝ P.position 0):=
    (coordinateToEuclidean.hasFDerivAt.comp 0 (P.analytic 0 inside).differentiableAt.hasFDerivAt).fderiv
  obtain ⟨eq,ort⟩:=(conformalCoordinateDerivatives_iff_dot (P.analytic 0 inside).differentiableAt).mp (P.conformal 0 inside)
  have or:inner ℝ (fderiv ℝ X 0 1) (fderiv ℝ X 0 I)=0:=by rw [d0,inner_eq_dot];exact ort
  have ss:‖fderiv ℝ X 0 1‖^2=‖fderiv ℝ X 0 I‖^2:=by
    rw [d0,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_eq_dot,inner_eq_dot];exact eq
  have nn:‖fderiv ℝ X 0 1‖=‖fderiv ℝ X 0 I‖:=by nlinarith [norm_nonneg (fderiv ℝ X 0 1),norm_nonneg (fderiv ℝ X 0 I)]
  have regular:Injective (fderiv ℝ X 0):=d0 ▸ surfaceCartesianEquiv.symm.injective.comp (P.regular 0 inside)
  obtain ⟨ρ,ρp,_,_,disk⟩:=A.leaf_contains_patch_nbhd xr yx P
  intro mx
  apply harmonic_conformal_disk_rejects_log_maximum p n rp ep sm har or nn regular
  have near:Tendsto X (𝓝 0) (𝓝[closure (A.leaf x)] y):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact P.center ▸ sm.continuousAt.tendsto
    · filter_upwards [ball_mem_nhds (0:ℂ) ρp] with z hz
      exact subset_closure (disk z hz).1
  have h:=near.eventually mx
  change ∀ᶠ w in 𝓝 0, _ ≤ ε*physicalRadialLog p r (X 0)-(inner ℝ n (X 0)-inner ℝ n p)
  rw [show X 0=y from P.center]
  exact h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.no_log_maximum_on_actual_leaf
