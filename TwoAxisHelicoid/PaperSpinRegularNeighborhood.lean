import TwoAxisHelicoid.PaperSpinSmoothInverseNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem SpinOpenSmoothPositiveCollar.regular_neighborhood {u : SpinEmbeddedCircle Y} {K : SpinAnnularCollar u.curve.map}
    (positive : SpinOpenSmoothPositiveCollar u K) (f : C(Y,ℝ)) {e : ℝ}
    (normal : ∀ (q : OrientationCircle) (r : ℝ),r∈Icc (-1:ℝ) 1 → f (K.chart (q,r))=e*Real.sin (Real.pi*r/2))
    (q : OrientationCircle) : ∀ᶠ y in 𝓝 (u.curve.map q), ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f y := by
  obtain ⟨F,a,δ,h,strong,pa,dp,eq⟩ := positive
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  let y := u.curve.map (t:OrientationCircle)
  let c := chartAt ℂ y
  let B := spinThickParameter F
  let z : ℂ := (t:ℂ)
  let g := c ∘ B
  let S := f ∘ c.symm
  let N := fun w : ℂ=>e*Real.sin ((Real.pi/(2*δ))*w.im)
  have img : B z=y := by simpa [B,z,spinThickParameter] using h.center (t:OrientationCircle)
  have src : B z∈c.source := img ▸ mem_chart_source ℂ y
  have gz : g z=c y := congrArg c img
  obtain ⟨L,ld⟩ := spin_normal_thickening_has_inv_derivative u.curve h t (pa _)
  change HasStrictFDerivAt g (L:ℂ→L[ℝ]ℂ) z at ld
  have smoothN : ContDiff ℝ ∞ N := contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul Complex.imCLM.contDiff))
  have radial (w : ℂ) : K.chart ((w.re:OrientationCircle),w.im/δ)=B w := by
    rw [eq]
    change F ((w.re:OrientationCircle),δ*(w.im/δ))=F ((w.re:OrientationCircle),w.im)
    rw [show δ*(w.im/δ)=w.im from by field_simp]
  have inBand : ∀ᶠ w in 𝓝 z,w.im/δ∈Ioo (-1:ℝ) 1 := (Complex.continuous_im.div_const δ).continuousAt
    (isOpen_Ioo.mem_nhds (by simp [z]))
  have corr : S ∘ g =ᶠ[𝓝 z] N := by
    filter_upwards [(h.smooth t).continuousAt (c.open_source.mem_nhds src),inBand] with w wm band
    change f (c.symm (c (B w)))=_
    rw [c.left_inv wm]
    change f (B w)=N w
    rw [←radial w,normal _ _ ⟨band.1.le,band.2.le⟩]
    dsimp [N]
    congr 2
    ring
  have sg : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ g x := by
    filter_upwards [strong t,(h.smooth t).continuousAt (c.open_source.mem_nhds src)] with x hx hs
    exact ((smoothSurfaceChart_at y hs).comp x hx).contDiffAt
  have sS := spin_smooth_profile_near_regular_parameter ld sg smoothN corr
  rw [gz] at sS
  have inSrc := c.open_source.mem_nhds (mem_chart_source ℂ y)
  filter_upwards [(c.continuousAt (mem_chart_source ℂ y)) sS,inSrc] with v sv vs
  change ContDiffAt ℝ ∞ S (c v) at sv
  have hcomp := sv.contMDiffAt.comp v (smoothSurfaceChart_at y vs)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds vs] with w hw
  exact congrArg f (c.left_inv hw).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOpenSmoothPositiveCollar.regular_neighborhood
