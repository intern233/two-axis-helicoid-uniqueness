import TwoAxisHelicoid.PaperSpinSlitFiberCounting
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "P" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_regular_in_smooth_chart (e:OpenPartialHomeomorph Y ℂ) (fw:∀x∈e.source,ContMDiffAt P P ∞ e x)
    (bw:∀z∈e.target,ContMDiffAt P P ∞ e.symm z) {f:Y→ℝ} (sf:ContMDiff P 𝓘(ℝ) ∞ f)
    {y:Y} (ys:y∈e.source) (reg:spinSurfaceRegularAt f y):fderiv ℝ (f ∘ e.symm) (e y)≠0:=by
  rintro null
  obtain ⟨a,ac,nz⟩:=reg
  let c:=chartAt ℂ a
  have az:c y∈c.target:=c.map_source ac
  have back:Tendsto c.symm (𝓝 (c y)) (𝓝 y):=by simpa only [c.left_inv ac] using (c.symm.continuousAt az).tendsto
  have eq:(f ∘ e.symm) ∘ (e ∘ c.symm) =ᶠ[𝓝 (c y)] f ∘ c.symm:=by
    filter_upwards [back (e.open_source.mem_nhds ys)] with z hz
    exact congrArg f (e.left_inv hz)
  have kd:DifferentiableAt ℝ (f ∘ e.symm) (e y):=((sf.contMDiffAt.comp (e y) (bw _ (e.map_source ys))).contDiffAt).differentiableAt (by simp)
  have hd:DifferentiableAt ℝ (e ∘ c.symm) (c y):=by
    have hh:ContMDiffAt P P ∞ e (c.symm (c y)):=by rw [c.left_inv ac];exact fw _ ys
    exact ((hh.comp (c y) (smoothSurfaceChartInverse_at a az)).contDiffAt).differentiableAt (by simp)
  have center:(e ∘ c.symm) (c y)=e y:=congrArg e (c.left_inv ac)
  apply nz
  change fderiv ℝ (f ∘ c.symm) (c y)=0
  rw [←eq.fderiv_eq (𝕜:=ℝ),fderiv_comp _ (center ▸ kd) hd,center,null,ContinuousLinearMap.zero_comp]

theorem spin_horizontal_not_tangent {L:ℂ→L[ℝ] ℝ} (nz:L≠0) {w:ℂ} (vertical:w.im≠0) (kill:L w=0):L 1≠0:=by
  intro zero
  have eval (z:ℂ):L z=z.re*L 1+z.im*L I:=by
    have d:z.re • (1:ℂ)+z.im • I=z:=by apply Complex.ext <;> simp
    calc
      L z=L (z.re • (1:ℂ)+z.im • I):=congrArg L d.symm
      _=_:=by simp only [map_add,map_smul,smul_eq_mul]
  have iz:L I=0:=by
    rw [eval,zero,mul_zero,zero_add] at kill
    exact (mul_eq_zero.mp kill).resolve_left vertical
  apply nz
  ext z
  simp [eval z,zero,iz]

theorem spin_slit_horizontal_hasDerivAt {k:ℂ→ℝ} {x s:ℝ} (kd:DifferentiableAt ℝ k (spinSlitPoint x s))
    (nz:fderiv ℝ k (spinSlitPoint x s)≠0) {z:ℝ→ℂ} {t:ℝ} (zr:DifferentiableAt ℝ z t)
    (loc:z t=spinSlitPoint x s) (vert:deriv (fun r=>(z r).im) t≠0) (germ:k ∘ z =ᶠ[𝓝 t] fun _=>0):
    ∃v:ℝ,v≠0 ∧ HasDerivAt (fun w=>k (spinSlitPoint w s)) v x :=by
  let w:=deriv z t
  have vi:w.im≠0:=by
    have vv:HasDerivAt (fun r=>(z r).im) w.im t:=imCLM.hasFDerivAt.comp_hasDerivAt t zr.hasDerivAt
    exact vv.deriv ▸ vert
  let L:=fderiv ℝ k (spinSlitPoint x s)
  have kill:L w=0:=by
    have hh:HasDerivAt (k ∘ z) (L w) t:=by
      have derivk:HasFDerivAt k L (z t):=loc ▸ kd.hasFDerivAt
      exact derivk.comp_hasDerivAt t zr.hasDerivAt
    exact hh.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq germ)
  have grad:=spin_horizontal_not_tangent nz vi kill
  have line:HasDerivAt (fun r=>spinSlitPoint r s) 1 x:=by
    exact (show HasDerivAt (fun r:ℝ=>(r:ℂ)) 1 x from ofRealCLM.hasDerivAt).add_const _
  exact ⟨_,grad,kd.hasFDerivAt.comp_hasDerivAt x line⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_slit_horizontal_hasDerivAt
