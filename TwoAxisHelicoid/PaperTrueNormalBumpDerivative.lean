import TwoAxisHelicoid.PaperSmoothCircleNormalThickening

/-! Along the central circle a physical chart displacement increases the
transverse derivative by exactly its real weight times the rotated tangent. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinThick_radial_continuous {F : SpinThickMap Y} (t : ℝ) (cf : ContinuousAt (spinThickParameter F) (t:ℂ)) :
    ContinuousAt (fun s : ℝ=>F ((t:OrientationCircle),s)) 0 := by
  let R := fun s : ℝ=>(t:ℂ)+(s:ℂ)*I
  have d : Continuous R := by dsimp [R];fun_prop
  have atzero : R 0=(t:ℂ) := by simp [R]
  have composed : ContinuousAt (spinThickParameter F ∘ R) 0 := (atzero ▸ cf).comp d.continuousAt
  simpa [Function.comp_def,R,spinThickParameter] using composed

theorem spinThickChartBump_build {u : RegularSpinCurve Y} {F : SpinThickMap Y} {a : OrientationCircle→ℝ}
    (old : SpinNormalThickening u F a) (su : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (y : Y) (β : SurfaceCircleBump) (sup : tsupport β.value⊆u.map ⁻¹' (chartAt ℂ y).source) :
    SpinNormalThickening u (spinThickChartBump u F y β) (fun t=>a t+β.value t) := by
  let G := spinThickChartBump u F y β
  have ctr (q : OrientationCircle) : G (q,0)=u.map q := (spinThickChartBump_unchanged (q,0) (Or.inl rfl)).trans (old.center q)
  have sm := spinThickChartBump_smooth old su y β sup
  refine ⟨ctr,sm,?_⟩
  intro t b mb
  let q := (t:OrientationCircle)
  let c := chartAt ℂ y
  let h := chartAt ℂ b
  let p := u.map q
  let f := circleRealParameter u.map
  let A := fun s : ℝ=>F (q,s)
  let B := fun s : ℝ=>G (q,s)
  have baseA : A 0=p := old.center q
  have baseB : B 0=p := ctr q
  have state : ContinuousAt A 0 := spinThick_radial_continuous _ (old.smooth t).continuousAt
  have state' : ContinuousAt B 0 := spinThick_radial_continuous _ (sm t).continuousAt
  by_cases z : β.value q=0
  · have eq : B=A := funext (fun s=>spinThickChartBump_unchanged (q,s) (Or.inr z))
    change HasDerivAt (h ∘ B) (((a q+β.value q:ℝ):ℂ)*I*deriv (h ∘ f) t) 0
    rw [eq,z,add_zero]
    exact old.radial t b mb
  · have ym : p∈c.source := sup (subset_tsupport _ (show q∈Function.support β.value from z))
    let v := deriv (c ∘ f) t
    let N := (β.value q:ℂ)*I*v
    let D := fun s : ℝ=>c (A s)+(s:ℂ)*N
    have prior : HasDerivAt (c ∘ A) ((a q:ℂ)*I*v) 0 := old.radial t y ym
    have dD : HasDerivAt D ((a q:ℂ)*I*v+N) 0 := by
      change HasDerivAt (fun s : ℝ=>c (A s)+(s:ℂ)*N) _ 0
      have line : HasDerivAt (fun s : ℝ=>(s:ℂ)*N) N 0 := by
        simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (Complex.ofRealCLM.hasDerivAt (x:=0)).mul_const N
      exact prior.fun_add line
    have d0 : D 0=c p := by simp [D,baseA]
    have near : c ∘ B =ᶠ[𝓝 (0:ℝ)] D := by
      filter_upwards [state (c.open_source.mem_nhds (baseA ▸ ym)),dD.continuousAt (c.open_target.mem_nhds (d0 ▸ c.map_source ym))] with s ms ds
      change c (spinThickChartBump u F y β (q,s))=D s
      change F (q,s)∈(chartAt ℂ y).source at ms
      rw [spinThickChartBump,ite_eq_left ms]
      have eq : c (F (q,s))+(s:ℂ)*(β.value q:ℂ)*I*spinNormalVelocity u.map c q=D s := by
        change c (F (q,s))+(s:ℂ)*(β.value q:ℂ)*I*v=c (F (q,s))+(s:ℂ)*((β.value q:ℂ)*I*v)
        ring
      rw [eq]
      exact c.right_inv ds
    have der := dD.congr_of_eventuallyEq near
    have mb' : p∈h.source := mb
    have dy := spin_transition_velocity y b B 0 state' (baseB ▸ ym) (baseB ▸ mb') der
    have smc : ContDiffAt ℝ ∞ (c ∘ f) t :=
      ((smoothSurfaceChart_at y (show f t∈c.source from ym)).comp t (su t)).contDiffAt
    have tangent := (spin_transition_velocity y b f t f.continuous.continuousAt ym mb'
      (smc.differentiableAt (by simp)).hasDerivAt).deriv
    change HasDerivAt (h ∘ B) (((a q+β.value q:ℝ):ℂ)*I*deriv (h ∘ f) t) 0
    convert dy using 1
    change ((a q+β.value q:ℝ):ℂ)*I*deriv (h ∘ f) t=
      deriv (h ∘ c.symm) (c (B 0))*((a q:ℂ)*I*v+N)
    change deriv (h ∘ f) t=deriv (h ∘ c.symm) (c p)*v at tangent
    rw [tangent,baseB]
    push_cast
    dsimp only [N]
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinThickChartBump_build
