import TwoAxisHelicoid.PaperSurfaceDoubleCharge

/-! Small two-parameter perturbations admit smooth, regular representatives with
the exact prescribed chart coordinates and an actual homotopy to the starting circle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem surfaceDoubleCharged_regular_homotopic_circles (y : Y) (u : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map)) (ψ : C(OrientationCircle,ℂ))
    (hψ : ContDiff ℝ ∞ (circleRealParameter ψ)) (supp : tsupport ψ⊆u.map ⁻¹' (chartAt ℂ y).source) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 0,∃ w : RegularSpinCurve Y,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map) ∧
      (∀ p,w.map p=surfaceDoubleCharged (chartAt ℂ y) u.map ψ z p) ∧ ContinuousMap.Homotopic u.map w.map := by
  let c := chartAt ℂ y
  let f := circleRealParameter u.map
  let θ := circleRealParameter ψ
  let q := fun t : ℝ=>(t:OrientationCircle)
  have cq : Continuous q := QuotientAddGroup.continuous_mk
  let K := Icc (0:ℝ) 1 ∩ q ⁻¹' tsupport ψ
  have ck : IsCompact K := isCompact_Icc.inter_right ((isClosed_tsupport ψ).preimage cq)
  have smoothC (t : ℝ) (m : f t∈c.source) : ContDiffAt ℝ ∞ (c ∘ f) t :=
    ((smoothSurfaceChart_at y m).comp t (hu t)).contDiffAt
  have reg (t : ℝ) : SmoothRegularSurfaceGerm f t := ⟨hu t,u.regular t⟩
  have dθ : Continuous (deriv θ) := (contDiff_infty_iff_deriv.mp hψ).2.continuous
  let η : ℝ → ℂ := fun t=>θ t ^ 2
  have hη : ContDiff ℝ ∞ η := hψ.pow 2
  have dη : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
  have regular : ∀ᶠ z : ℂ × ℂ in 𝓝 0,∀ t∈K,deriv (c ∘ f) t+deriv θ t*z.1+deriv η t*z.2≠0 := by
    apply ck.eventually_forall_of_forall_eventually
    intro t ht
    have m := supp ht.2
    have dc : ContinuousAt (deriv (c ∘ f)) t := ((smoothC t m).fderiv_right (m:=0) (by simp)).continuousAt.clm_apply (continuousAt_const (y:=(1:ℝ)))
    have cm : ContinuousAt (fun q : (ℂ × ℂ) × ℝ=>deriv (c ∘ f) q.2+deriv θ q.2*q.1.1+deriv η q.2*q.1.2) (0,t) :=
      ((ContinuousAt.comp (g:=deriv (c ∘ f)) (f:=fun q : (ℂ × ℂ) × ℝ=>q.2) (x:=(0,t)) dc continuous_snd.continuousAt).add (by fun_prop)).add (by fun_prop)
    exact cm.eventually_ne (by simpa using (reg t).fixed_chart_velocity_ne_zero y m)
  obtain ⟨d,dp,keep⟩ := Metric.mem_nhds_iff.mp (surfaceDoubleCharged_eventually_stays (isClosed_tsupport ψ).isCompact supp)
  filter_upwards [regular,Metric.ball_mem_nhds (0:ℂ × ℂ) dp] with z original hz
  have inside : ∀ r∈Icc (0:ℝ) 1,SurfaceDoubleChargeStays c u.map ψ (r • z) := by
    intro r hr
    apply keep
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr.2).trans_lt (by simpa only [mem_ball,dist_zero_right] using hz)
  have atz : SurfaceDoubleChargeStays c u.map ψ z := by simpa using inside 1 (by norm_num)
  obtain ⟨v,vv,hom⟩ := surfaceDoubleCharged_homotopy supp inside
  let F := circleRealParameter v
  have rf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SmoothRegularSurfaceGerm F t := by
    by_cases h : q t∈tsupport ψ
    · have m : f t∈c.source := supp h
      have V : ∀ᶠ s in 𝓝 t,f s∈c.source := f.continuous.continuousAt (c.open_source.mem_nhds m)
      let G := fun s : ℝ=>c (f s)+θ s*z.1+η s*z.2
      have sG : ContDiffAt ℝ ∞ G t := ((smoothC _ m).add (hψ.contDiffAt.mul contDiffAt_const)).add
        (hη.contDiffAt.mul contDiffAt_const)
      have coords (s : ℝ) (hs : f s∈c.source) : c (F s)=G s := by
        change c (v (q s))=G s
        rw [vv]
        exact surfaceDoubleCharged_coordinates atz hs
      have member (s : ℝ) (hs : f s∈c.source) : F s∈c.source := by
        change v (q s)∈c.source
        rw [vv]
        exact (surfaceDoubleCharged_source_iff atz _).mpr hs
      have wG : G t∈c.target := (coords t m) ▸ c.map_source (member t m)
      have agrees : F=ᶠ[𝓝 t] c.symm ∘ G := by
        filter_upwards [V] with s hs
        change F s=c.symm (G s)
        rw [←coords s hs,c.left_inv (member s hs)]
      have sf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ F t :=
        ((smoothSurfaceChartInverse_at y wG).comp t sG.contMDiffAt).congr_of_eventuallyEq agrees
      have val : F t∈c.source := by rw [agrees.self_of_nhds];exact c.map_target wG
      apply SmoothRegularSurfaceGerm.of_fixed_chart y val sf
      have coord : c ∘ F=ᶠ[𝓝 t] G := V.mono (fun s hs=>coords s hs)
      have dg : deriv G t = deriv (c ∘ f) t+deriv θ t*z.1+deriv η t*z.2 :=
        ((((smoothC _ m).differentiableAt (by simp)).hasDerivAt.add ((hψ.differentiable (by simp) t).hasDerivAt.mul_const z.1)).add
          ((hη.differentiable (by simp) t).hasDerivAt.mul_const z.2)).deriv
      rw [coord.deriv_eq,dg]
      exact original t ⟨ht,h⟩
    · apply (reg t).congr
      filter_upwards [cq.continuousAt.eventually ((isClosed_tsupport ψ).isOpen_compl.mem_nhds h)] with s hs
      change v (q s)=u.map (q s)
      rw [vv,surfaceDoubleCharged,surfaceChartBumped_at_zero_value _ (image_eq_zero_of_notMem_tsupport hs)]
  have seam : (fun t : ℝ=>F (t+1))=ᶠ[𝓝 0] F := Eventually.of_forall (circleRealParameter_periodic v)
  obtain ⟨w,sw,eq,_⟩ := regular_surface_curve_of_closed_collar F rf seam
  have equal : w.map=v := by
    apply ContinuousMap.ext
    have h : (fun p=>w.map p)=(fun p=>v p) := AddCircle.Ico_ext 1 0 (fun t ht=>eq t ⟨ht.1,by linarith [ht.2]⟩)
    intro p
    exact congrFun h p
  exact ⟨w,sw,fun p=>by rw [equal,vv],equal.symm ▸ hom⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfaceDoubleCharged_regular_homotopic_circles
