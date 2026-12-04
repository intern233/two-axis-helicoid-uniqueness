import TwoAxisHelicoid.PaperSpinCriticalBandMotion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f w : Y→ℝ} {h : ℝ}
variable (B : SpinCriticalBandMotion f w h)

def SpinCriticalBandMotion.forward (u : Y × ℝ) : Y := (B.T u).1
def SpinCriticalBandMotion.backward (y : Y) : Y × ℝ := B.T.symm (y,f y-h)

theorem SpinCriticalBandMotion.forward_smooth {u : Y × ℝ} (hu : u∈spinLocalizedMorseBand f w h B.radius) :
    ContMDiffAt RI Rp ∞ B.forward u :=
  contMDiffAt_fst.comp u (B.T.contMDiffOn_toFun.contMDiffAt (B.T.open_source.mem_nhds (B.source u hu).1))

theorem SpinCriticalBandMotion.backward_smooth (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {y : Y} (hy : y∈spinPhysicalMorseBand f h B.radius) :
    ContMDiffAt Rp RI ∞ B.backward y :=
  (B.T.contMDiffOn_invFun.contMDiffAt (B.T.open_target.mem_nhds (B.target y hy).1)).comp y
    (contMDiffAt_id.prodMk ((sf y).sub contMDiffAt_const))

def SpinCriticalBandMotion.homeomorph (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) :
    spinLocalizedMorseBand f w h B.radius ≃ₜ spinPhysicalMorseBand f h B.radius where
  toFun u := ⟨B.forward u.1,by
    change |f (B.T u.1).1-h|≤B.radius
    rw [(B.source u.1 u.2).2.2,add_sub_cancel_left]
    exact u.2.1⟩
  invFun y := ⟨B.backward y.1,(B.target y.1 y.2).2.2⟩
  left_inv u := by
    apply Subtype.ext
    obtain ⟨hs,time,height⟩ := B.source u.1 u.2
    have eq : ((B.T u.1).1,f (B.T u.1).1-h)=B.T u.1 := Prod.ext rfl (by rw [height,add_sub_cancel_left,time])
    change B.T.symm ((B.T u.1).1,f (B.T u.1).1-h)=u.1
    rw [eq]
    exact B.T.left_inv hs
  right_inv y := by
    apply Subtype.ext
    exact congrArg Prod.fst (B.T.right_inv (B.target y.1 y.2).1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr (fun u=> (B.forward_smooth u.2).continuousAt.comp continuous_subtype_val.continuousAt)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr (fun y=> (B.backward_smooth sf y.2).continuousAt.comp continuous_subtype_val.continuousAt)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinCriticalBandMotion.homeomorph
