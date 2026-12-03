import TwoAxisHelicoid.AbelianIntegralDevelopment
import TwoAxisHelicoid.PaperHeightCriticalLocal
import TwoAxisHelicoid.HolomorphicImmersionCoordinateChange
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]

/-- The holomorphic differential of each true Euclidean coordinate in
a harmonic conformal atlas, including at critical points of that coordinate. -/
theorem actual_harmonic_immersion_coordinate_disks_with_radius (X:M→Fin 3→ℝ)
    (harm:∀ e∈atlas ℂ M,HarmonicImmersionChart X e) (k:Fin 3)
    (r:M→ℝ) (rp:∀ p,0<r p) (rin:∀ p,ball (chartAt ℂ p p) (r p)⊆(chartAt ℂ p).target):
    ∃ A:HolomorphicCoefficientDisks M,A.radius=r ∧ A.compatibleOneForm ∧
      ∀ p z,A.coefficient p z=immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) z k:=by
  classical
  let A:HolomorphicCoefficientDisks M:={
    radius:=r
    radius_pos:=rp
    ball_target:=rin
    coefficient:=fun p z=>immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) z k
    analytic:=fun p z hz=>scalarComplexCoefficient_analyticAt ((harm _ (chart_mem_atlas ℂ p) z (rin p hz)).1 k)}
  refine ⟨A,rfl,?_,fun _ _=>rfl⟩
  intro i j x hx
  let e:=chartAt ℂ i
  let d:=chartAt ℂ j
  let z:=e x
  let u:=d ∘ e.symm
  have xi:x∈e.source:=hx.1.1
  have xj:x∈d.source:=hx.2.1
  have zt:z∈e.target:=e.map_source xi
  have inv:e.symm z=x:=e.left_inv xi
  have du:u z=d x:=congrArg d inv
  have hi:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ i)
  have hj:=IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ j)
  have atX:e.symm z∈d.source:=inv ▸ xj
  have hol:ContDiffAt ℂ ω u z:=contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hj atX).comp z (contMDiffAt_symm_of_mem_maximalAtlas hi zt))
  have nz:u z∈d.target:=du ▸ d.map_source xj
  have dx:DifferentiableAt ℝ (X ∘ d.symm) (u z):=
    (analyticAt_pi_iff.mpr (fun b=>_root_.HarmonicAt.analyticAt ((harm _ (chart_mem_atlas ℂ j) (u z) nz).1 b))).differentiableAt
  have eq:(X ∘ e.symm)=ᶠ[𝓝 z](X ∘ d.symm) ∘ u:=by
    filter_upwards [(e.symm.continuousAt zt).eventually (d.open_source.mem_nhds atX)] with w hw
    exact (congrArg X (d.left_inv hw)).symm
  have coeff:immersionComplexCoefficient (X ∘ e.symm) z k=
      immersionComplexCoefficient ((X ∘ d.symm) ∘ u) z k:=by
    unfold immersionComplexCoefficient scalarComplexCoefficient
    have D:fderiv ℝ (fun w=>(X ∘ e.symm) w k) z=fderiv ℝ (fun w=>((X ∘ d.symm) ∘ u) w k) z:=
      (eq.fun_comp (fun v=>v k)).fderiv_eq (𝕜:=ℝ)
    rw [D]
  change immersionComplexCoefficient (X ∘ e.symm) z k=immersionComplexCoefficient (X ∘ d.symm) (d x) k*deriv u z
  rw [coeff,immersionComplexCoefficient_comp_holomorphic dx (hol.differentiableAt (by simp)).hasDerivAt,du,mul_comm]

theorem actual_harmonic_immersion_coordinate_disks (X:M→Fin 3→ℝ)
    (harm:∀ e∈atlas ℂ M,HarmonicImmersionChart X e) (k:Fin 3):
    ∃ A:HolomorphicCoefficientDisks M,A.compatibleOneForm ∧
      ∀ p z,A.coefficient p z=immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) z k:=by
  classical
  have rad (p:M):∃ r:ℝ,0<r ∧ ball (chartAt ℂ p p) r⊆(chartAt ℂ p).target:=
    Metric.mem_nhds_iff.mp ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  choose r rp rin using rad
  obtain ⟨A,_,h,c⟩:=actual_harmonic_immersion_coordinate_disks_with_radius X harm k r rp rin
  exact ⟨A,h,c⟩

end
end TwoAxisHelicoid.Paper
