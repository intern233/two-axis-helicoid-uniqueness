import TwoAxisHelicoid.PaperSpinRegularSlabParity
import TwoAxisHelicoid.PaperSpinSurfaceSmoothMorseChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology Manifold ContDiff SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "Sq" => 𝓘(ℝ,ℝ × ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A full round disk with actual everywhere smooth forward and inverse
coordinates, on which the signed Morse model is a pointwise identity. -/
theorem spin_critical_actual_coordinate_disk {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) {y:Y}
    (morse : spinSurfaceMorseAt f y) (critical : ¬spinSurfaceRegularAt f y) :
    ∃ (s t R:ℝ) (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞),s*s=1 ∧ t*t=1 ∧ 0<R ∧
      y∈c.source ∧ c y=0 ∧ c.target=ball 0 R ∧
      ∀ w∈c.source,f w=f y+s*(c w).re^2+t*(c w).im^2 := by
  obtain ⟨s,t,q,ss,tt,ys,qy,forward,backward,model⟩ := spin_surface_smooth_morse_chart sf morse critical
  let A:=Complex.equivRealProdCLM.symm
  let C:=q.trans A.toHomeomorph.toOpenPartialHomeomorph
  have cs : y∈C.source := ⟨ys,mem_univ _⟩
  have cz : C y=0 := by change A (q y)=0;rw [qy,map_zero]
  have target : (0:ℂ)∈C.target := cz ▸ C.map_source cs
  have at0 : C.symm 0=y := (congrArg C.symm cz.symm).trans (C.left_inv cs)
  have infty : Tendsto C.symm (𝓝 (0:ℂ)) (𝓝 y) := by simpa only [at0] using (C.symm.continuousAt target).tendsto
  have A0 : Tendsto A.symm (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [map_zero] using (A.symm.continuous.continuousAt (x:=0)).tendsto
  have localInfo : ∀ᶠ z:ℂ in 𝓝 0, z∈C.target ∧ ContMDiffAt Rplane Rplane ∞ C.symm z ∧
      ContMDiffAt Rplane Rplane ∞ C (C.symm z) ∧ f (C.symm z)=f y+s*z.re^2+t*z.im^2 := by
    filter_upwards [C.open_target.mem_nhds target,A0.eventually backward,infty.eventually forward,infty.eventually model] with z zs zb zf zm
    refine ⟨zs,zb.comp z A.symm.contDiff.contMDiff.contMDiffAt,A.contDiff.contMDiff.contMDiffAt.comp _ zf,?_⟩
    have coord : q (C.symm z)=A.symm z := by
      apply A.injective
      change C (C.symm z)=A (A.symm z)
      rw [C.right_inv zs,A.apply_symm_apply]
    rw [coord] at zm
    exact zm
  obtain ⟨R,rp,all⟩ := Metric.mem_nhds_iff.mp localInfo
  let e:=(C.symm.restr (ball 0 R)).symm
  have eqTarget : e.target=ball 0 R := by
    change (C.symm.restr (ball 0 R)).source=_
    rw [C.symm.restr_source' _ isOpen_ball]
    exact inter_eq_right.mpr (fun _ h=>(all h).1)
  have eqSource {w:Y} (ws:w∈e.source) : C.symm (C w)=w := e.left_inv ws
  have good {w:Y} (ws:w∈e.source) : C w∈ball 0 R := eqTarget ▸ e.map_source ws
  let c : PartialDiffeomorph Rplane Rplane Y ℂ ∞ :=
    { e with
      contMDiffOn_toFun := fun w ws => (eqSource ws ▸ (all (good ws)).2.2.1).contMDiffWithinAt
      contMDiffOn_invFun := fun _ wz=> (all (eqTarget ▸ wz)).2.1.contMDiffWithinAt }
  have src : y∈e.source := by
    have zt : (0:ℂ)∈e.target := eqTarget ▸ mem_ball_self rp
    exact at0 ▸ e.map_target zt
  refine ⟨s,t,R,c,ss,tt,rp,src,cz,eqTarget,?_⟩
  intro w ws
  have h := (all (good ws)).2.2.2
  rwa [eqSource ws] at h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_critical_actual_coordinate_disk
