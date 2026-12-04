import TwoAxisHelicoid.PaperOpenMinimalGraphHopfBarrier
import TwoAxisHelicoid.PlanarDriftBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped NNReal ContDiff

/-- An interior upper gradient bound about a boundary point, together
with convergence to zero at that point along a single radius, bounds
the entire interior function by distance to that point times the same constant. -/
theorem disk_gap_bound_from_nearby_gradient {c y : ℂ} {r δ : ℝ} (hr : 0<r) (dp : 0<δ)
    (hy : y∈sphere c r) (f : ℂ → ℝ) (ε : ℝ≥0)
    (diff : ∀ z∈ball c r, DifferentiableAt ℝ f z)
    (bnd : ∀ z∈ball c r, dist z y<δ → ‖fderiv ℝ f z‖ ≤ ε)
    (zero : Tendsto (f ∘ diskRadialApproach c y) atTop (𝓝 0)) :
    ∀ z∈ball c r, dist z y<δ → |f z| ≤ (ε:ℝ)*dist z y := by
  let V:=ball c r ∩ ball y δ
  have lip : LipschitzOnWith ε f V := (((convex_ball c r).inter (convex_ball y δ))).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz => diff z hz.1) (fun z hz => bnd z hz.1 hz.2)
  intro z hz near
  have cv := diskRadialApproach_tendsto c y
  have le : dist (f z) 0 ≤ (ε:ℝ)*dist z y := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=f z)).dist zero) (tendsto_const_nhds.mul (tendsto_const_nhds.dist cv))
    filter_upwards [cv.eventually (ball_mem_nhds y dp)] with n hn
    exact lip.dist_le_mul _ ⟨hz,near⟩ _ ⟨diskRadialApproach_mem hr (sphere_subset_closedBall hy) n,hn⟩
  simpa only [Real.dist_eq,sub_zero] using le

/-- A strictly positive radial barrier and boundary value zero force definite
gradient size arbitrarily close to the boundary, without any assumed boundary regularity. -/
theorem open_disk_radial_barrier_forces_gradient {c y : ℂ} {r k t : ℝ}
    (hr : 0<r) (hk : 0<k) (ht : 0<t) (hy : y∈sphere c r) (f : ℂ→ℝ)
    (diff : ∀ z∈ball c r,DifferentiableAt ℝ f z)
    (zero : Tendsto (f ∘ diskRadialApproach c y) atTop (𝓝 0))
    (lower : ∀ z∈ball c r,r/2≤dist z c → t*planarRadialBarrier c k r z≤f z) :
    ∃ η : ℝ, 0<η ∧ ∀ δ : ℝ, 0<δ → ∃ z∈ball c r, dist z y<δ ∧ η<‖fderiv ℝ f z‖ := by
  let B:=planarRadialBarrier c k r
  let v:=c-y
  obtain ⟨b0,bp⟩ := planar_radial_barrier_inward hr hk (mem_sphere.mp hy)
  let d:=planePartial v B y
  have dpos : 0<d := bp
  let η:=t*d/(2*r)
  have ep : 0<η := by dsimp [η];positivity
  refine ⟨η,ep,?_⟩
  intro δ dp
  by_contra! bnd
  let E : ℝ≥0 := ⟨η,ep.le⟩
  have upper := disk_gap_bound_from_nearby_gradient hr dp hy f E diff bnd zero
  let γ (s:ℝ) := y+s • v
  have cg : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have g0 : γ 0=y := by simp [γ]
  have gdist (s:ℝ) : dist (γ s) y=|s| *r := by
    have vn : ‖v‖=r := by rw [← dist_eq_norm c y,dist_comm];exact hy
    change dist (y+s • v) y=_
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,vn]
  have crad (s:ℝ) (hs:s<1) : dist (γ s) c=(1-s)*r := by
    have eq : γ s-c=(1-s) • (y-c) := by dsimp only [γ,v];rw [sub_smul,one_smul,smul_sub,smul_sub];abel
    rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs),← dist_eq_norm y c,mem_sphere.mp hy]
  have dh : HasDerivAt (fun s:ℝ => t*B (γ s)) (t*d) 0 := by
    have h := parameter_line_hasDerivAt (f:=B) (v:=v) (z:=y) (t:=0)
      (by simpa using (planarRadialBarrier_analytic c y k r).differentiableAt)
    simpa only [zero_smul,add_zero,d] using h.const_mul t
  have limit := (hasDerivAt_iff_tendsto_slope_left_right.mp dh).2
  have cap : t*d ≤ η*r := by
    apply le_of_tendsto limit
    have cn : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 y) := (g0 ▸ cg.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
        cn.eventually (ball_mem_nhds y dp)] with s hs hs' near
    change 0<s at hs
    have radial := crad s (by linarith)
    have ins : γ s∈ball c r := by change dist (γ s) c < r;rw [radial];nlinarith
    have hl := lower _ ins (by rw [radial];nlinarith)
    have hu := upper _ ins near
    rw [gdist,abs_of_pos hs] at hu
    rw [slope_def_field,g0,show B y=0 from b0,mul_zero,sub_zero,sub_zero]
    apply (div_le_iff₀ hs).mpr
    change |f (γ s)| ≤ η*(s*r) at hu
    nlinarith only [hl,hu,le_abs_self (f (γ s))]
  have exactη : η*(2*r)=t*d := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_pos ht dpos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_disk_radial_barrier_forces_gradient
