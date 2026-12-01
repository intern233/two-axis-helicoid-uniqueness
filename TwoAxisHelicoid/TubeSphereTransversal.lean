import TwoAxisHelicoid.TubeCornerSurface
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
Discharging the transversality hypothesis of the corner region barrier.

If the sphere `∂B(x₀,R)` is transverse to a closed embedded regular surface
(at every surface point on the sphere some chart tangent vector pairs
nontrivially with the radius, the form produced by
`dense_regular_extrinsic_sphere_centers`), then near the corner the gradient
of the distance to the surface is never the outward radial unit vector:
`D d(x)(x-x₀) < ‖x-x₀‖` for `x` off the surface, at distance at most `ℓ₁`
from it and within `2ℓ₁` of the sphere. Near a corner point the gradient is
`± N(ζ x)` (`tube_local_normal_distance`), orthogonal to a chart tangent
vector which pairs nontrivially with `x-x₀` by continuity; strict
Cauchy–Schwarz gives the inequality, and compactness of the closed ball
makes the neighbourhood uniform. Consequently the corner barrier of
`tube_corner_region_barrier` exists with no transversality hypothesis left.

Reuses `tube_local_normal_distance` (TubeLocalDistance), the chart lemmas of
TubeChartShape, `tube_surface_isClosed` (TubeNearestPoint) and
`tube_corner_region_barrier` (TubeCornerSurface).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Strict Cauchy–Schwarz against a unit vector orthogonal to a vector which
pairs nontrivially with `w`. -/
theorem tube_inner_lt_norm {u T w : 𝔼} (unit : ‖u‖=1) (perp : ⟪u,T⟫=0) (cross : ⟪T,w⟫≠0) :
    ⟪u,w⟫<‖w‖ := by
  by_contra h
  push Not at h
  have le : ⟪u,w⟫≤‖w‖ := by
    have := real_inner_le_norm u w
    rwa [unit,one_mul] at this
  have eq : ⟪u,w⟫=‖w‖ := le_antisymm le h
  have zero : ‖w-‖w‖•u‖^2=0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,real_inner_comm,eq,unit,
      Real.norm_of_nonneg (norm_nonneg _)]
    ring
  have hw : w=‖w‖•u :=
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero))
  apply cross
  rw [hw,real_inner_smul_right,real_inner_comm,perp,mul_zero]

variable {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}

/-- Near a surface point at which a chart tangent vector pairs nontrivially
with the radius, the distance gradient is not the outward radial unit vector. -/
theorem tube_sphere_transversal_local (embedded : IsClosedEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (hr : RegularImmersionChart Y e) (x₀ : 𝔼) {q : M}
    (hq : q∈e.source) {v : ℂ}
    (cross : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) v),
      x₀-coordinateToEuclidean (Y q)⟫≠0) :
    ∀ᶠ y in 𝓝 (coordinateToEuclidean (Y q)),0 < infDist y (range (coordinateToEuclidean ∘ Y)) →
      fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) y (y-x₀)<‖y-x₀‖ := by
  obtain ⟨ζ,τ,center,near⟩ := tube_local_normal_distance embedded hr hq
  have hz : e q∈e.target := e.map_source hq
  have ζcont : ContinuousAt ζ (coordinateToEuclidean (Y q)) :=
    near.self_of_nhds.2.2.1.continuousAt
  have Pcont : ContinuousAt (fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)))
      (ζ (coordinateToEuclidean (Y q))) := by
    rw [center]
    exact ((tube_chart_position_contDiffAt hr hz).fderiv_right (m := 1) (by simp)).continuousAt
  have gcont : ContinuousAt (fun y => ⟪fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (ζ y) v,
      y-x₀⟫) (coordinateToEuclidean (Y q)) :=
    ((Pcont.comp ζcont).clm_apply continuousAt_const).inner (continuousAt_id.sub continuousAt_const)
  have g0 : ⟪fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (ζ (coordinateToEuclidean (Y q))) v,
      coordinateToEuclidean (Y q)-x₀⟫≠0 := by
    rw [center,tube_chart_position_fderiv hr hz]
    intro h
    apply cross
    rw [← neg_sub,inner_neg_right]
    have h' : ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e q) v),
        coordinateToEuclidean (Y q)-x₀⟫=0 := h
    rw [h',neg_zero]
  filter_upwards [near.eventually_nhds,near,gcont.eventually_ne g0] with y hnear hy hg hpos
  obtain ⟨target,smoothτ,_,_,grad,_,_,_,dist⟩ := hy
  have τne : τ y≠0 := by
    intro h
    rw [dist,h,abs_zero] at hpos
    exact lt_irrefl _ hpos
  have eqd : (fun y' => infDist y' (range (coordinateToEuclidean ∘ Y)))=ᶠ[𝓝 y]
      fun y' => |τ y'| :=
    hnear.mono fun y' h => h.2.2.2.2.2.2.2.2
  have hτ : HasFDerivAt τ (fderiv ℝ τ y) y :=
    (smoothτ.differentiableAt (by simp)).hasFDerivAt
  have habs : HasFDerivAt (fun y' => |τ y'|) ((SignType.sign (τ y) : ℝ)•fderiv ℝ τ y) y :=
    hτ.abs τne
  rw [eqd.fderiv_eq,habs.fderiv,grad]
  have unitN := tube_chart_normal_unit hr target
  have hσ : |(SignType.sign (τ y) : ℝ)|=1 := by
    rcases lt_or_gt_of_ne τne with h|h
    · simp [sign_neg h]
    · simp [sign_pos h]
  have unitU : ‖(SignType.sign (τ y) : ℝ)•euclideanUnitChartNormal (Y ∘ e.symm) (ζ y)‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,hσ,unitN,one_mul]
  have perpU : ⟪(SignType.sign (τ y) : ℝ)•euclideanUnitChartNormal (Y ∘ e.symm) (ζ y),
      fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (ζ y) v⟫=0 := by
    rw [real_inner_smul_left,tube_chart_normal_tangent hr target v,mul_zero]
  have key := tube_inner_lt_norm unitU perpU hg
  rw [real_inner_smul_left] at key
  simpa only [_root_.smul_apply,innerSL_apply_apply,smul_eq_mul] using key

variable [ChartedSpace ℂ M]

/-- Transversality of the sphere gives the corner condition near the sphere,
uniformly. -/
theorem tube_sphere_transversal (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) (x₀ : 𝔼) {R : ℝ} (hR : 0<R)
    (transverse : ∀ q : M,dist (coordinateToEuclidean (Y q)) x₀=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀-coordinateToEuclidean (Y q)⟫≠0) :
    ∃ ℓ₁>0,ℓ₁<R/2 ∧ ∀ x,x∉range (coordinateToEuclidean ∘ Y) →
      infDist x (range (coordinateToEuclidean ∘ Y))≤ℓ₁ → ‖x-x₀‖≤R → R-‖x-x₀‖≤2*ℓ₁ →
        fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x (x-x₀)<‖x-x₀‖ := by
  have closed := tube_surface_isClosed embedded
  let W : Set 𝔼 := {y | ∀ᶠ y' in 𝓝 y,0 < infDist y' (range (coordinateToEuclidean ∘ Y)) →
    fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) y' (y'-x₀)<‖y'-x₀‖}
  have Wopen : IsOpen W := isOpen_setOfPred_eventually_nhds
  have sphereW : ∀ q : M,‖coordinateToEuclidean (Y q)-x₀‖=R → coordinateToEuclidean (Y q)∈W := by
    intro q hq
    obtain ⟨p,hp,v,hv⟩ := transverse q (by rw [dist_eq_norm]; exact hq)
    exact tube_sphere_transversal_local embedded (regular p) x₀ hp hv
  have emptyW : range (coordinateToEuclidean ∘ Y)=∅ → ∀ y,y∈W := by
    intro he y
    show ∀ᶠ y' in 𝓝 y,_
    exact Filter.Eventually.of_forall fun y' hy' => by
      rw [he,infDist_empty] at hy'
      exact absurd hy' (lt_irrefl 0)
  let g : 𝔼 → ℝ := fun x => infDist x (range (coordinateToEuclidean ∘ Y))+(R-‖x-x₀‖)
  have gcont : Continuous g :=
    (continuous_infDist_pt _).add (continuous_const.sub (continuous_id.sub continuous_const).norm)
  obtain ⟨μ,μpos,hμ⟩ : ∃ μ>0,∀ x∈closedBall x₀ R \ W,μ≤g x := by
    rcases (closedBall x₀ R \ W).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    · obtain ⟨x,hx,hmin⟩ :=
        ((isCompact_closedBall x₀ R).diff Wopen).exists_isMinOn h gcont.continuousOn
      refine ⟨g x,?_,fun y hy => isMinOn_iff.mp hmin y hy⟩
      have hxb : ‖x-x₀‖≤R := by rw [← dist_eq_norm]; exact hx.1
      have n1 : 0≤ infDist x (range (coordinateToEuclidean ∘ Y)) := infDist_nonneg
      by_contra hle
      push Not at hle
      have h1 : infDist x (range (coordinateToEuclidean ∘ Y))=0 := by
        simp only [g] at hle
        linarith
      have h2 : ‖x-x₀‖=R := by
        simp only [g] at hle
        linarith
      apply hx.2
      rcases (range (coordinateToEuclidean ∘ Y)).eq_empty_or_nonempty with he|hne
      · exact emptyW he x
      · obtain ⟨q,hq⟩ := (closed.mem_iff_infDist_zero hne).mpr h1
        subst hq
        exact sphereW q h2
  refine ⟨min (μ/4) (R/4),lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hxS hd hball hshell
  have m1 := min_le_left (μ/4) (R/4)
  have m2 := min_le_right (μ/4) (R/4)
  have xW : x∈W := by
    by_contra hxW
    have := hμ x ⟨by rw [mem_closedBall,dist_eq_norm]; exact hball,hxW⟩
    simp only [g] at this
    linarith
  have xW' : ∀ᶠ y' in 𝓝 x,0 < infDist y' (range (coordinateToEuclidean ∘ Y)) →
      fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) y' (y'-x₀)<‖y'-x₀‖ := xW
  rcases (range (coordinateToEuclidean ∘ Y)).eq_empty_or_nonempty with he|hne
  · have hfun : (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))=fun _ => (0:ℝ) := by
      funext y
      rw [he,infDist_empty]
    rw [hfun,fderiv_const_apply]
    have : 0<‖x-x₀‖ := by linarith
    simpa using this
  · exact xW'.self_of_nhds ((closed.notMem_iff_infDist_pos hne).mp hxS)

/-- The corner region barrier for a sphere transverse to the surface. -/
theorem tube_transverse_region_barrier (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x₀ : 𝔼) {R : ℝ} (hR : 0<R)
    (transverse : ∀ q : M,dist (coordinateToEuclidean (Y q)) x₀=R → ∃ p : M,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀-coordinateToEuclidean (Y q)⟫≠0) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω →
      Ω⊆ball x₀ R \ range (coordinateToEuclidean ∘ Y) →
      IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω) →
      IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
        (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ) := by
  obtain ⟨ℓ₀,ℓ₀pos,barrier⟩ := tube_corner_region_barrier embedded regular minimal x₀ hR
  obtain ⟨ℓ₁,ℓ₁pos,_,trans⟩ := tube_sphere_transversal embedded regular x₀ hR transverse
  refine ⟨min ℓ₀ ℓ₁,lt_min ℓ₀pos ℓ₁pos,fun ℓ hℓ hℓ' Ω hΩ hsub clopen =>
    barrier ℓ hℓ (hℓ'.trans_le (min_le_left _ _)) Ω hΩ hsub clopen fun x hx hd hb => ?_⟩
  have hℓ1 : ℓ≤ℓ₁ := (hℓ'.trans_le (min_le_right _ _)).le
  have hxb : ‖x-x₀‖<R := by
    have := (hsub hx).1
    rwa [mem_ball,dist_eq_norm] at this
  exact trans x (hsub hx).2 (hd.trans hℓ1) hxb.le (by linarith)

/-- The transverse corner barrier for an original smooth helicoid. -/
theorem original_transverse_region_barrier (s : OriginalSmoothHelicoid) (x₀ : 𝔼) {R : ℝ}
    (hR : 0<R)
    (transverse : ∀ q : s.carrier,dist (coordinateToEuclidean (s.position q)) x₀=R → ∃ p : s.carrier,
      q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀-coordinateToEuclidean (s.position q)⟫≠0) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω → Ω⊆ball x₀ R \ s.image →
      IsOpen ((ball x₀ R \ s.image) \ Ω) →
      IsTubeRegionBarrier s.image Ω x₀ R (2*ℓ) (tubeBarrier Ω s.image x₀ R ℓ) :=
  tube_transverse_region_barrier s.closedEmbedding
    (smooth_surface_regular_manifold_chart s.smooth s.immersion) s.minimal x₀ hR transverse

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_inner_lt_norm
#print axioms TwoAxisHelicoid.tube_sphere_transversal_local
#print axioms TwoAxisHelicoid.tube_sphere_transversal
#print axioms TwoAxisHelicoid.tube_transverse_region_barrier
#print axioms TwoAxisHelicoid.original_transverse_region_barrier
