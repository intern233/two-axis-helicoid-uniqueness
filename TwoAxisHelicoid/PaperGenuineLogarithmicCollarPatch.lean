import TwoAxisHelicoid.PaperPrescribedNoFillRoundCollar
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric TopologicalSpace
open scoped Topology Manifold ContDiff ComplexOrder

/-- A logarithmic window inside any prescribed neighborhood of an ideal
point is a genuine maximal-atlas chart, with its actual inverse parameter
and radial coordinate. It excludes both angular overlap and the omitted core. -/
theorem genuine_logarithmic_collar_window {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] {d:OpenPartialHomeomorph M ℂ} {r R:ℝ} (rp:0<r) (rR:r<R)
    (atlas:d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) {u:ℂ} (hu:‖u‖=r) {V:Set ℂ} (nv:V∈𝓝 u) :
    ∃e:OpenPartialHomeomorph M ℂ,∃A:ℝ,0<A ∧ e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      (∀z:ℂ,e.symm z=d.symm (u*Complex.exp z)) ∧
      ∀z:ℂ, z.re∈Ioo 0 A → |z.im|≤A → z∈e.target ∧ u*Complex.exp z∈V ∧ u*Complex.exp z∈d.target := by
  have un:u≠0:=norm_pos_iff.mp (hu.symm ▸ rp)
  let L:=Complex.expOpenPartialHomeomorph.trans (Homeomorph.mulLeft₀ u un).toOpenPartialHomeomorph
  let e:=d.trans L.symm
  have leq (z:ℂ):L z=u*Complex.exp z:=rfl
  have lieq (z:ℂ):L.symm z=Complex.log (u⁻¹*z):=rfl
  have smooth:e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M:=by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro p hp
      have dp:p∈d.source:=hp.1
      have cut:u⁻¹*d p∈Complex.slitPlane:=hp.2.2
      have lin:ContDiffAt ℂ ω (fun z:ℂ=>u⁻¹*z) (d p):=contDiffAt_const.mul contDiffAt_id
      have log:ContDiffAt ℂ ω (fun z:ℂ=>Complex.log (u⁻¹*z)) (d p):=(Complex.contDiffAt_log cut).comp _ lin
      exact ((contMDiffAt_iff_contDiffAt.mpr log).comp p (contMDiffAt_of_mem_maximalAtlas atlas dp)).contMDiffWithinAt
    · intro z hz
      have dt:L z∈d.target:=hz.2
      have exp:ContDiffAt ℂ ω (fun z:ℂ=>u*Complex.exp z) z:=contDiffAt_const.mul Complex.contDiff_exp.contDiffAt
      exact ((contMDiffAt_symm_of_mem_maximalAtlas atlas dt).comp z (contMDiffAt_iff_contDiffAt.mpr exp)).contMDiffWithinAt
  let J:ℂ→ℂ:=fun z=>u*Complex.exp z
  have cj:Continuous J:=continuous_const.mul Complex.continuous_exp
  have neigh:J ⁻¹' (V∩{z:ℂ|‖z‖<R})∈𝓝 (0:ℂ):=by
    apply cj.continuousAt.preimage_mem_nhds
    rw [show J 0=u by simp [J]]
    exact inter_mem nv ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖<R from hu.trans_lt rR))
  obtain ⟨ε,ep,loc⟩:=Metric.mem_nhds_iff.mp neigh
  let A:=min (ε/4) 1
  have ap:0<A:=lt_min (by positivity) zero_lt_one
  refine ⟨e,A,ap,smooth,fun _=>rfl,?_⟩
  intro z x y
  have small:z∈ball (0:ℂ) ε:=by
    rw [mem_ball_zero_iff]
    have b:=Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos x.1] at b
    linarith [x.2,min_le_left (ε/4) 1]
  have inside:=loc small
  have rj:r<‖J z‖:=by
    rw [show ‖J z‖=r*Real.exp z.re by simp [J,Complex.norm_exp,hu]]
    simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr x.1) rp
  have dom:J z∈d.target:=by rw [target];exact ⟨rj,inside.2⟩
  have source:z∈L.source:=by
    refine ⟨?_,mem_univ _⟩
    change z.im∈Ioo (-Real.pi) Real.pi
    have p:=abs_le.mp y
    have a:A≤1:=min_le_right .. 
    constructor <;> linarith [Real.pi_gt_three,p.1,p.2]
  exact ⟨⟨source,dom⟩,inside.1,dom⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_logarithmic_collar_window

