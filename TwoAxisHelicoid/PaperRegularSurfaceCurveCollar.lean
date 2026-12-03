import TwoAxisHelicoid.PaperGeometricCrossingSpinCorrection

/-! Smooth regular surface curves, affine changes of time, and closing an actual smooth collar. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Smoothness and nonzero actual velocity at a single real parameter. -/
structure SmoothRegularSurfaceGerm (f : ℝ → Y) (t : ℝ) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ f t
  regular : deriv (chartAt ℂ (f t) ∘ f) t≠0

namespace SmoothRegularSurfaceGerm
theorem congr {f g : ℝ → Y} {t : ℝ} (hf : SmoothRegularSurfaceGerm f t) (eq : g =ᶠ[𝓝 t] f) :
    SmoothRegularSurfaceGerm g t := by
  refine ⟨hf.smooth.congr_of_eventuallyEq eq,?_⟩
  rw [eq.self_of_nhds]
  have hd : chartAt ℂ (f t) ∘ g =ᶠ[𝓝 t] chartAt ℂ (f t) ∘ f :=
    eq.fun_comp _
  rw [hd.deriv_eq]
  exact hf.regular

theorem of_fixed_chart {f : ℝ → Y} {t : ℝ} (y : Y) (mem : f t ∈ (chartAt ℂ y).source)
    (hs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ f t) (vel : deriv (chartAt ℂ y ∘ f) t≠0) :
    SmoothRegularSurfaceGerm f t := by
  refine ⟨hs,?_⟩
  let e := chartAt ℂ (f t)
  let c := chartAt ℂ y
  let g := c ∘ e.symm
  let r := e ∘ f
  have hd : ContDiffAt ℝ ∞ r t := (contMDiffAt_iff_target.mp hs).2.contDiffAt
  have hc : ContDiffAt ℂ ω g (r t) := chart_transition_holomorphic_at mem
  have eq : c ∘ f =ᶠ[𝓝 t] g ∘ r := by
    have he := hs.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ (f t)))
    filter_upwards [he] with x hx
    exact congrArg c (e.left_inv hx).symm
  intro h0
  have hz : HasDerivAt r 0 t := by
    change deriv r t=0 at h0
    simpa only [← h0] using (hd.differentiableAt (by simp)).hasDerivAt
  have hh := ((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hz
  apply vel
  rw [eq.deriv_eq]
  simpa using hh.deriv

theorem reparam {f : ℝ → Y} {g : ℝ → ℝ} {t : ℝ} (hf : SmoothRegularSurfaceGerm f (g t))
    (hg : ContDiffAt ℝ ∞ g t) (nz : deriv g t≠0) : SmoothRegularSurfaceGerm (f ∘ g) t := by
  refine ⟨hf.smooth.comp t hg.contMDiffAt,?_⟩
  let a := chartAt ℂ (f (g t)) ∘ f
  have ha : ContDiffAt ℝ ∞ a (g t) := (contMDiffAt_iff_target.mp hf.smooth).2.contDiffAt
  have h := (ha.differentiableAt (by simp)).hasDerivAt.scomp t (hg.differentiableAt (by simp)).hasDerivAt
  change deriv (a ∘ g) t≠0
  rw [h.deriv]
  exact smul_ne_zero nz hf.regular
end SmoothRegularSurfaceGerm

/-- Close an actual smooth regular interval into a periodic regular circle. Equality in
a neighborhood at the seam ensures agreement of the curves' full smooth germs. -/
theorem regular_surface_curve_of_closed_collar (f : ℝ → Y)
    (hf : ∀ t∈Icc (0:ℝ) 1,SmoothRegularSurfaceGerm f t)
    (seam : (fun t : ℝ => f (t+1)) =ᶠ[𝓝 0] f) :
    ∃ k : RegularSpinCurve Y,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ => k.map (t : OrientationCircle)) ∧
      (∀ t∈Icc (0:ℝ) 1,k.map (t : OrientationCircle)=f t) ∧
      ∀ t∈Ico (0:ℝ) 1,(fun s : ℝ => k.map (s : OrientationCircle)) =ᶠ[𝓝 t] f := by
  have h01 : f 0=f 1 := by simpa using seam.self_of_nhds.symm
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := fun t ht => (hf t ht).smooth.continuousAt.continuousWithinAt
  let k : C(OrientationCircle,Y) := ⟨AddCircle.liftIco 1 0 f,AddCircle.liftIco_zero_continuous h01 hc⟩
  let K := fun t : ℝ => k (t : OrientationCircle)
  have coe (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : K t=f t := AddCircle.liftIco_zero_coe_apply ht
  have per : Function.Periodic K 1 := fun t => congrArg k (AddCircle.coe_add_period 1 t)
  have germ (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : K =ᶠ[𝓝 t] f := by
    rcases ht.1.eq_or_lt with eq|pos
    · subst t
      filter_upwards [seam,Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with s hs hi
      by_cases z : 0≤ s
      · exact coe s ⟨z,hi.2⟩
      · have hsi : s+1∈Ico (0:ℝ) 1 := ⟨by linarith [hi.1],by linarith⟩
        exact (per s).symm.trans ((coe _ hsi).trans hs)
    · filter_upwards [Ioo_mem_nhds pos ht.2] with s hs
      exact coe s ⟨hs.1.le,hs.2⟩
  have reg (t : ℝ) : SmoothRegularSurfaceGerm K t := by
    let n : ℤ := ⌊t⌋
    let a : ℝ := t-(n:ℝ)
    have ha : a∈Ico (0:ℝ) 1 := ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
    have ra := (hf a ⟨ha.1,ha.2.le⟩).congr (germ a ha)
    let g := fun s : ℝ => s-(n:ℝ)
    have hg : ContDiff ℝ ∞ g := contDiff_id.sub contDiff_const
    have dg : deriv g t=1 := ((hasDerivAt_id t).sub_const (n:ℝ)).deriv
    have rg := SmoothRegularSurfaceGerm.reparam (g:=g) (t:=t) ra hg.contDiffAt (by rw [dg]; norm_num)
    apply rg.congr
    filter_upwards with s
    have h := per.zsmul n (s-(n:ℝ))
    simpa [g,zsmul_eq_mul] using h
  refine ⟨⟨k,fun t=>(reg t).smooth.of_le (by simp),fun t=>(reg t).regular⟩,fun t=>(reg t).smooth,?_,germ⟩
  intro t ht
  rcases ht.2.eq_or_lt with eq|lt
  · subst t
    exact (by simpa only [zero_add] using per 0 : K 1=K 0).trans ((coe 0 (by norm_num)).trans h01)
  · exact coe t ⟨ht.1,lt⟩

end TwoAxisHelicoid.Paper
