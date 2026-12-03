import TwoAxisHelicoid.MinimalSurfaceComplexStructure
import TwoAxisHelicoid.UnorientedIsothermalChartHarmonic
import TwoAxisHelicoid.GaussianCurvatureNaturality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- A regular immersion chart is a smooth chart for the original atlas
when the latter also consists of charts of the same regular immersion. -/
theorem regular_chart_in_original_smooth_atlas {F:M→Fin 3→ℝ}
    (hr:∀ q:M,RegularImmersionChart F (chartAt ℂ q)) {e:OpenPartialHomeomorph M ℂ}
    (reg:RegularImmersionChart F e) : e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M := by
  apply e.mem_maximalAtlas_of_contMDiffOn
  · intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuousAt hq,?_⟩
    let c:=chartAt ℂ q
    have qc:q∈c.source:=mem_chart_source ℂ q
    have within : c q∈(c.symm.trans e).source:=⟨c.map_source qc,by change c.symm (c q)∈e.source; rwa [c.left_inv qc]⟩
    simpa only [c,mfld_simps] using! (regularImmersionChart_transition (hr q) reg within).contDiffWithinAt
      (s:=range 𝓘(ℝ,ℂ))
  · intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuousAt hz,?_⟩
    let c:=chartAt ℂ (e.symm z)
    have within : z∈(e.symm.trans c).source:=⟨hz,mem_chart_source ℂ _⟩
    simpa only [c,mfld_simps] using! (regularImmersionChart_transition reg (hr (e.symm z)) within).contDiffWithinAt
      (s:=range 𝓘(ℝ,ℂ))

/-- Construct a centered smooth isothermal coordinate at each point of
an immersed regular minimal surface. A transverse normal is chosen at a
single point and need not extend as an orientation of the whole leaf. -/
theorem centered_real_minimal_isothermal_chart {F:M→Fin 3→ℝ}
    (hr:∀ q:M,RegularImmersionChart F (chartAt ℂ q))
    (hm:∀ q:M,coordinateMeanCurvature (F ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p:M) : ∃ e:OpenPartialHomeomorph M ℂ,p∈e.source ∧ e p=0 ∧
      e∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M ∧ InducedIsothermalChart F e := by
  let c:=chartAt ℂ p
  have pc:p∈c.source:=mem_chart_source ℂ p
  have zt:=c.map_source pc
  let N:=surfaceTangentCross (F ∘ c.symm) (c p)
  have nz:N≠0:=surfaceTangentCross_ne_zero_of_injective (hr p _ zt).2
  have dot:N ⬝ᵥ N≠0:=fun z=>nz (dotProduct_self_eq_zero.mp z)
  have minimal:∀ᶠ w in 𝓝 (c p),coordinateMeanCurvature (F ∘ c.symm) w=0 :=
    mem_of_superset (c.open_target.mem_nhds zt) (fun _ hw=>minimal_surface_chart_meanCurvature_zero hr hm (hr p) hw)
  obtain ⟨d,hd,pd⟩:= minimal_patch_oriented_isothermal (F:=F) (N:=fun _=>N) continuous_const pc
    ((hr p _ zt).1.of_le (by norm_num)) (hr p _ zt).2 minimal dot
  let e:=d.trans (Homeomorph.addRight (-(d p))).toOpenPartialHomeomorph
  let tr:=fun w:ℂ=>w+ -(-(d p))
  have eq : F ∘ e.symm=(F ∘ d.symm) ∘ tr:=rfl
  have smooth (z:ℂ) : ContDiffAt ℝ ∞ tr z:=contDiffAt_id.add contDiffAt_const
  have dz (z:ℂ) : HasFDerivAt tr (ContinuousLinearMap.id ℝ ℂ) z:=(hasFDerivAt_id z).add_const _
  have der (z:ℂ) (hz:z∈e.target) : fderiv ℝ (F ∘ e.symm) z=fderiv ℝ (F ∘ d.symm) (tr z) := by
    rw [eq,fderiv_comp z ((hd.1 (tr z) hz.2).1.differentiableAt (by simp)) (dz z).differentiableAt,(dz z).fderiv]
    rfl
  have reg : RegularImmersionChart F e := by
    intro z hz
    obtain ⟨s,inj⟩:=hd.1 (tr z) hz.2
    refine ⟨eq ▸ s.comp z (smooth z),?_⟩
    rwa [der z hz]
  refine ⟨e,⟨pd,mem_univ _⟩,add_neg_cancel _,regular_chart_in_original_smooth_atlas hr reg,reg,?_⟩
  intro z hz
  obtain ⟨a,pos,factor⟩:=(hd.2 (tr z) hz.2).1
  obtain ⟨equal,orth,_⟩:=conformal_immersion_of_metric_factor _ pos factor
  apply (conformalCoordinateDerivatives_iff_dot ((reg z hz).1.differentiableAt (by simp))).mpr
  rw [der z hz]
  exact ⟨equal,orth⟩

end TwoAxisHelicoid.Paper
