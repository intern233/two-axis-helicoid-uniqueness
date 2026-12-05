import TwoAxisHelicoid.PaperUniformOriginalPhysicalVelocityFromLimitDiskChordBounds
import TwoAxisHelicoid.PaperOriginalNormalLimitsAtUnitSphereSupportMinima
import TwoAxisHelicoid.PaperScaledPhysicalCurveNormalVariation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

/-- Two same-sphere minima on a single real plaque cost a definite amount of
original curvature. The threshold uses the chart's uniform chord constants and
therefore applies to different leaves passing through a single regular neighborhood. -/
theorem ActualRegularLimitPatch.small_original_curvature_isolates_unit_support_minima
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    (ap:∀i,0<a i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {d c C B R:ℝ}(dp:0<d)(db:d<1/4096)(cp:0<C)(bp:0≤B)(rp:0<R)
    (low:B*(C+‖coordinateToEuclidean‖)<c)
    (chord:∀u∈closedBall (0:ℂ) d,∀v∈closedBall (0:ℂ) d,
      c*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
      dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤C*dist u v)
    (curv:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,dist (a i • coordinateToEuclidean (s.position w)) x<R→
      surfaceCurvatureScale (fun q=>a i • s.position q) w≤B)
    (unit:‖x‖=1)(minimum:IsLocalMinOn (fun y:E3=>‖y‖^2) L x):
    let F:=coordinateToEuclidean ∘ Q.position
    ∀ᶠ z in 𝓝 (0:ℂ),‖F z‖=1→IsLocalMinOn (fun y:E3=>‖y‖^2) L (F z)→z=0:=by
  intro F
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun (i:ℕ)(z:ℂ)=>a i • X (Q.parameter i z)
  have center:F 0=x:=Q.center
  have z0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have u0:‖F 0‖=1:=by rw [center,unit]
  have m0:IsLocalMinOn (fun y:E3=>‖y‖^2) L (F 0):=by rw [center];exact minimum
  obtain ⟨n,sn,ln⟩:=Q.its_original_normal_at_a_unit_support_minimum_is_radial ap normal z0 u0 m0
  obtain ⟨b,bp',bd,paths⟩:=Q.original_radial_velocity_from_limit_chord_bound dp db cp (fun u hu v hv=>(chord u hu v hv).2) rp
  have ct:ContinuousAt F 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 z0).continuousAt
  filter_upwards [ball_mem_nhds (0:ℂ) bp',ct.eventually (ball_mem_nhds (F 0) zero_lt_one)] with z zb near uz mz
  have zd:z∈closedBall (0:ℂ) d:=ball_subset_closedBall (ball_subset_ball bd.le zb)
  obtain ⟨m,sm,lm⟩:=Q.its_original_normal_at_a_unit_support_minimum_is_radial ap normal (closedBall_subset_ball db zd) uz mz
  have cost:dist m n≤B*((C+‖coordinateToEuclidean‖)*‖z‖):=by
    apply le_of_tendsto (lm.dist ln)
    filter_upwards [curv,paths] with i small path
    let γ:=fun t:ℝ=>Q.parameter i (t • z)
    have h:=original_scaled_curve_normal_variation s normal (ap i) (γ:=γ) bp (fun t ht=>(path z zb t ht).2.1)
      (fun t ht=>small _ (path z zb t ht).1) (fun t ht=>(path z zb t ht).2.2)
    change ‖N (X (Q.parameter i ((1:ℝ) • z)))-N (X (Q.parameter i ((0:ℝ) • z)))‖≤_ at h
    simpa only [X,comp_apply,one_smul,zero_smul,dist_eq_norm] using h
  have compared:=short_unit_sphere_chord_le_signed_distance u0 (mem_ball.mp near).le sn sm
  have lower:c*‖z‖≤dist (F z) (F 0):=by
    simpa only [F,comp_apply,dist_zero_right] using (chord z zd 0 (mem_closedBall_self dp.le)).1
  by_contra non
  have key:=mul_lt_mul_of_pos_right low (norm_pos_iff.mpr non)
  rw [mul_assoc] at key
  exact (lower.trans (compared.trans cost)).not_gt key
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.small_original_curvature_isolates_unit_support_minima
