import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private theorem observable_edist_of_radial_domination {M V:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖≤Real.sqrt (g.inner q v v))
    {G:E3→V} (sg:∀ z:E3,z≠0 → ContDiffAt ℝ 1 G z)
    (bound:∀ z:E3,z≠0 → ∀ w:E3,‖fderiv ℝ G z w‖≤‖w‖/‖z‖)
    (p q:M) : edist (G (X p)) (G (X q))≤riemannianEDistOf g p q := by
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _) := ⟨g.toRiemannianMetric⟩
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,V) 1 (G ∘ X) :=
    fun m=>(sg _ (away m)).contMDiffAt.comp m (sx m)
  change edist ((G ∘ X) p) ((G ∘ X) q)≤Manifold.riemannianEDist 𝓘(ℝ,ℂ) p q
  apply edist_le_riemannianEDist_of_differential_bound smooth _ p q
  intro m v
  have gm := (sg _ (away m)).contMDiffAt.mdifferentiableAt one_ne_zero
  rw [mvfderiv_comp_apply m gm (sx.mdifferentiable one_ne_zero m) v,mvfderiv_eq_fderiv]
  change ‖fderiv ℝ G (X m) (mvfderiv 𝓘(ℝ,ℂ) X m v)‖≤_
  have normv : ‖v‖=Real.sqrt (g.inner m v v) := norm_eq_sqrt_real_inner v
  rw [normv]
  exact (bound _ (away m) _).trans (speed m v)

theorem intrinsic_dominated_radial_coordinates_lipschitz {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖≤Real.sqrt (g.inner q v v))
    :
    letI:=intrinsicSurfaceMetric g
    LipschitzWith 1 (fun q=>Real.log ‖X q‖) ∧
      LipschitzWith 1 (fun q=>(1/2:ℝ) • (‖X q‖⁻¹ • X q)) := by
  let _:=intrinsicSurfaceMetric g
  let R:=fun y:E3=>Real.log ‖y‖
  let D:=fun y:E3=>(1/2:ℝ) • (‖y‖⁻¹ • y)
  have sr (y:E3) (hy:y≠0) : ContDiffAt ℝ 1 R y :=
    (contDiffAt_id.norm ℝ hy).log (norm_ne_zero_iff.mpr hy)
  have sd (y:E3) (hy:y≠0) : ContDiffAt ℝ 1 D y := by
    change ContDiffAt ℝ 1 (fun w:E3=>(1/2:ℝ) • (‖w‖⁻¹ • w)) y
    exact (contDiffAt_const (c:=(1/2:ℝ))).smul (((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)
  have ang (y:E3) (hy:y≠0) (v:E3) : ‖fderiv ℝ D y v‖≤‖v‖/‖y‖ := by
    have a:=radial_log_direction_differentials hy v
    let U:=fun w:E3=>‖w‖⁻¹ • w
    have diff : DifferentiableAt ℝ U y :=
      (((contDiffAt_id (𝕜:=ℝ) (n:=1)).norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).differentiableAt one_ne_zero
        |>.smul (differentiableAt_id)
    have eq : fderiv ℝ D y v=(1/2:ℝ) • (fderiv ℝ U y v) :=
      congrArg (fun T:E3→L[ℝ]E3=>T v) (diff.hasFDerivAt.const_smul (1/2:ℝ)).fderiv
    rw [eq,norm_smul,Real.norm_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
    dsimp only [U]
    linarith only [a.2]
  have lr : LipschitzWith 1 (R ∘ X) := by
    intro p q
    simpa only [Function.comp_apply,ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using
      (observable_edist_of_radial_domination g sx away speed sr
        (fun _ hy v=>(radial_log_direction_differentials hy v).1) p q)
  have ld : LipschitzWith 1 (D ∘ X) := by
    intro p q
    simpa only [Function.comp_apply,ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using
      (observable_edist_of_radial_domination g sx away speed sd ang p q)
  exact ⟨lr,ld⟩

/-- Two puncture radials control the same metric's Cauchy sequences. Genuine
ambient disk barriers are needed only away from the two physical poles. -/
theorem complete_metric_of_two_dominated_pole_radials_and_regular_plaque_disks
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M][PreconnectedSpace M][SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M){X:M→E3}(p q:E3)
    (regular:∀a∈({p,q}:Set E3),ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 (fun z=>X z-a))
    (away:∀a∈({p,q}:Set E3),∀z,X z-a≠0)
    (speed:∀a∈({p,q}:Set E3),∀(z:M)(v:TangentSpace 𝓘(ℝ,ℂ) z),
      ‖mvfderiv 𝓘(ℝ,ℂ) (fun y=>X y-a) z v‖/‖X z-a‖≤Real.sqrt (g.inner z v v))
    {L:Set E3}(closedL:IsClosed L)(inside:∀z,X z∈L)
    (charts:∀z∈L,z≠p→z≠q→∃η b:ℝ,0<η ∧ 0<b ∧ ∀y:M,dist (X y) z<η →
      ∃(r:ℝ)(f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
        y∈f '' ball 0 r ∧ ∀w:ℂ,dist w 0=r→b≤dist (X (f w)) (X y)):
    RiemannianMetricComplete g:=by
  let _:=intrinsicSurfaceMetric g
  refine ⟨Metric.complete_of_cauchySeq_tendsto (fun u cu=>?_)⟩
  have atPole (a:E3)(ha:a∈({p,q}:Set E3)):
      ∃w:E3,w≠0 ∧ Tendsto (fun k=>X (u k)-a) atTop (𝓝 w) ∧
        ∀e:ℝ,0<e→∃d:ℝ,0<d ∧ ∃N:ℕ,∀k≥N,∀y:M,dist y (u k)<d→dist (X y-a) w<e:=by
    obtain ⟨lr,ld⟩:=intrinsic_dominated_radial_coordinates_lipschitz g (regular a ha) (away a ha) (speed a ha)
    exact radial_coordinates_control_physical_tubes (away a ha) lr ld cu
  obtain ⟨wp,np,cp,tp⟩:=atPole p (by simp)
  obtain ⟨wq,nq,cq,_⟩:=atPole q (by simp)
  have cv:Tendsto (fun k=>X (u k)) atTop (𝓝 (wp+p)):=by
    simpa only [sub_add_cancel,Function.comp_apply] using cp.add (tendsto_const_nhds (x:=p))
  have cvq:Tendsto (fun k=>X (u k)) atTop (𝓝 (wq+q)):=by
    simpa only [sub_add_cancel,Function.comp_apply] using cq.add (tendsto_const_nhds (x:=q))
  have onL:=closedL.mem_of_tendsto cv (Eventually.of_forall (fun k=>inside (u k)))
  have np':wp+p≠p:=fun h=>np (add_right_cancel (h.trans (zero_add p).symm))
  have nq':wp+p≠q:=by rw [tendsto_nhds_unique cv cvq];exact fun h=>nq (add_right_cancel (h.trans (zero_add q).symm))
  apply cauchy_converges_in_regular_plaque X cu _ (intrinsicSurfaceMetric_short_paths g) (charts _ onL np' nq')
  intro e ep
  obtain ⟨δ,dp,N,tube⟩:=tp e ep
  exact ⟨δ,dp,N,fun k hk y hy=>by simpa only [dist_eq_norm,sub_sub,add_comm p wp] using tube k hk y hy⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_dominated_radial_coordinates_lipschitz
#print axioms TwoAxisHelicoid.Paper.complete_metric_of_two_dominated_pole_radials_and_regular_plaque_disks
