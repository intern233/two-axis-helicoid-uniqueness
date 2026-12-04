import TwoAxisHelicoid.PaperSpinFredholmSolvability
import TwoAxisHelicoid.PaperMeromorphicLocalFrames

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Topology Set Bundle
open scoped Topology ContDiff Manifold ComplexConjugate

private theorem spinDbar_linear_columns (T : ℂ →L[ℝ] ℂ) (w : ℂ) :
    T w + I*T (I*w) = conj w*(T 1+I*T I) := by
  have expansion (u : ℂ) : T u = u.re • T 1+u.im • T I := by
    have decomp : u.re • (1:ℂ)+u.im • I=u := by simpa only [Complex.real_smul,mul_one] using u.re_add_im
    calc
      T u = T (u.re • (1:ℂ)+u.im • I) := congrArg T decomp.symm
      _ = _ := by rw [map_add,map_smul,map_smul]
  rw [expansion w,expansion (I*w)]
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem spinDbar_comp_holomorphic {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (h z))
    (hh : DifferentiableAt ℂ h z) :
    spinDbar (f ∘ h) z = conj (deriv h z)*spinDbar f (h z) := by
  let T := fderiv ℝ f (h z)
  have hc := hf.hasFDerivAt.comp z (hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  unfold spinDbar
  rw [hc.fderiv]
  change (T (1*deriv h z) + I*T (I*deriv h z))/2 = _
  rw [one_mul,spinDbar_linear_columns]
  ring

/-- The product of a holomorphic frame change and a pulled-back coefficient
transforms its d-bar by the line transition and the conjugate coordinate derivative. -/
theorem spinDbar_frame_coordinate_law {f h a : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (h z)) (hh : DifferentiableAt ℂ h z) (ha : DifferentiableAt ℂ a z) :
    spinDbar (fun w=>a w*f (h w)) z = a z*conj (deriv h z)*spinDbar f (h z) := by
  have h_comp := hf.comp z (hh.restrictScalars ℝ)
  have az := (spinDbar_eq_zero_iff (ha.restrictScalars ℝ)).2 ha
  change spinDbar (fun w=>a w*(f ∘ h) w) z = _
  rw [spinDbar_product (g:=f ∘ h) (ha.restrictScalars ℝ) h_comp,az,spinDbar_comp_holomorphic hf hh]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

/-- The open chart where both the surface coordinate and the chosen complex
line-bundle trivialization apply. -/
def spinLocalChartDomain (p : Y) : Set Y := (chartAt ℂ p).source ∩ (trivializationAt ℂ E p).baseSet

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
private theorem spinAtlas_local_factor (s : ∀ y,E y) (p q : Y) (y : Y) (hp : y∈spinLocalChartDomain E p)
    (hq : y∈spinLocalChartDomain E q) :
    bundleSectionLocalCoefficient E s p p (chartAt ℂ p y) =
      bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p (chartAt ℂ p y) *
      bundleSectionLocalCoefficient E s q q (chartAt ℂ q y) := by
  let e := trivializationAt ℂ E p
  let g := trivializationAt ℂ E q
  let A := g.linearEquivAt ℂ y hq.2
  have raw : s y = (A (s y)) • bundleUnitFrame E q y := by
    apply A.injective
    rw [map_smul]
    change A (s y) = A (s y)*A (A.symm 1)
    rw [A.apply_symm_apply,mul_one]
  unfold bundleSectionLocalCoefficient
  rw [(chartAt ℂ p).left_inv hp.1,(chartAt ℂ q).left_inv hq.1]
  have trans := congrArg (e.linearEquivAt ℂ y hp.2) raw
  rw [map_smul] at trans
  exact trans.trans (mul_comm _ _)

theorem originalSpinAtlas_dbar_overlap (s : ∀ y,E y) (p q : Y) (z : ℂ)
    (zt : z∈(chartAt ℂ p).target) (hp : (chartAt ℂ p).symm z∈spinLocalChartDomain E p)
    (hq : (chartAt ℂ p).symm z∈spinLocalChartDomain E q)
    (smooth : DifferentiableAt ℝ (bundleSectionLocalCoefficient E s q q)
      (((chartAt ℂ p).symm.trans (chartAt ℂ q)) z)) :
    let h := (chartAt ℂ p).symm.trans (chartAt ℂ q)
    let a := bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p
    spinDbar (bundleSectionLocalCoefficient E s p p) z =
      a z*conj (deriv h z)*spinDbar (bundleSectionLocalCoefficient E s q q) (h z) := by
  intro h a
  let c := chartAt ℂ p
  let c' := chartAt ℂ q
  let e := trivializationAt ℂ E p
  let y := c.symm z
  have pc := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p
  have qc := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q
  have hol : DifferentiableAt ℂ h z := (complexAtlas_realized_transition pc qc (show z∈h.source from ⟨zt,hq.1⟩)).analyticAt.differentiableAt
  have uu := bundleUnitFrame_holomorphic E q y hq.2
  have coord := (e.contMDiffAt_section_iff hp.2).1 uu
  have ha : AnalyticAt ℂ a z :=
    (coord.comp z (contMDiffAt_symm_of_mem_maximalAtlas pc zt)).contDiffAt.analyticAt
  have op (j : Y) : IsOpen (spinLocalChartDomain E j) := (chartAt ℂ j).open_source.inter (trivializationAt ℂ E j).open_baseSet
  have dom : ∀ᶠ w in 𝓝 z,c.symm w ∈ spinLocalChartDomain E p ∩ spinLocalChartDomain E q :=
    (c.continuousAt_symm zt).eventually ((op p|>.inter (op q)).mem_nhds ⟨hp,hq⟩)
  have eq : bundleSectionLocalCoefficient E s p p =ᶠ[𝓝 z] fun w=>a w * bundleSectionLocalCoefficient E s q q (h w) := by
    filter_upwards [dom,c.open_target.mem_nhds zt] with w hw wt
    have law := spinAtlas_local_factor E s p q (c.symm w) hw.1 hw.2
    change bundleSectionLocalCoefficient E s p p (c (c.symm w)) = a (c (c.symm w)) *
      bundleSectionLocalCoefficient E s q q (c' (c.symm w)) at law
    rw [c.right_inv wt] at law
    exact law
  have der := spinDbar_frame_coordinate_law smooth hol ha.differentiableAt
  exact (congrArg (fun T : ℂ →L[ℝ] ℂ =>(T 1+I*T I)/2) (eq.fderiv_eq (𝕜:=ℝ))).trans der

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbar_frame_coordinate_law
#print axioms TwoAxisHelicoid.Paper.originalSpinAtlas_dbar_overlap
