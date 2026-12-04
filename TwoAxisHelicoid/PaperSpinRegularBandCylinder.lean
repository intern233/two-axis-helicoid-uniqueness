import TwoAxisHelicoid.PaperSpinMorseBandMotion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : Y→ℝ} {a b : ℝ}
variable (B : SpinRegularBandProduct f a b)

def SpinRegularBandProduct.forward (w : Y × ℝ) : Y := (B.T (w.1,B.step w.2)).1

def SpinRegularBandProduct.backward (y : Y) : Y := (B.T.symm (y,B.step (f y))).1

theorem SpinRegularBandProduct.forward_smooth {y : Y} (h : f y=a) {t : ℝ} (ht : t∈Icc a b) :
    ContMDiffAt RI Rp ∞ B.forward (y,t) := by
  have d := (B.T.contMDiffOn_toFun.contMDiffAt (B.T.open_source.mem_nhds (B.source y t h ht).1))
  exact contMDiffAt_fst.comp (y,t) (d.comp (y,t) (contMDiffAt_fst.prodMk (B.smooth.contMDiff.contMDiffAt.comp (y,t) contMDiffAt_snd)))

theorem SpinRegularBandProduct.backward_smooth (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {y : Y} (hy : f y∈Icc a b) :
    ContMDiffAt Rp Rp ∞ B.backward y := by
  have d := B.T.contMDiffOn_invFun.contMDiffAt (B.T.open_target.mem_nhds (B.target y hy).1)
  exact contMDiffAt_fst.comp y (d.comp y (contMDiffAt_id.prodMk (B.smooth.contMDiff.contMDiffAt.comp y (sf y))))

theorem SpinRegularBandProduct.backward_forward {y : Y} (hy : f y=a) {t : ℝ} (ht : t∈Icc a b) :
    B.backward (B.forward (y,t))=y := by
  obtain ⟨hs,keep,height⟩ := B.source y t hy ht
  change (B.T.symm ((B.T (y,B.step t)).1,B.step (f (B.T (y,B.step t)).1))).1=y
  have pair : ((B.T (y,B.step t)).1,B.step t)=B.T (y,B.step t) := Prod.ext rfl keep.symm
  rw [height,pair]
  exact congrArg Prod.fst (B.T.left_inv hs)

theorem SpinRegularBandProduct.forward_backward {y : Y} (hy : f y∈Icc a b) : B.forward (B.backward y,f y)=y := by
  obtain ⟨hs,keep,_⟩ := B.target y hy
  change (B.T ((B.T.symm (y,B.step (f y))).1,B.step (f y))).1=y
  have pair : ((B.T.symm (y,B.step (f y))).1,B.step (f y))=B.T.symm (y,B.step (f y)) := Prod.ext rfl keep.symm
  rw [pair]
  exact congrArg Prod.fst (B.T.right_inv hs)

def SpinRegularBandProduct.cylinder (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) : (f ⁻¹' {a}) × Icc a b ≃ₜ f ⁻¹' Icc a b where
  toFun p := ⟨B.forward (p.1.1,p.2.1),by change f (B.T (p.1.1,B.step p.2.1)).1∈Icc a b;rw [(B.source p.1.1 p.2.1 p.1.2 p.2.2).2.2];exact p.2.2⟩
  invFun y := (⟨B.backward y.1,(B.target y.1 y.2).2.2⟩,⟨f y.1,y.2⟩)
  left_inv p := Prod.ext (Subtype.ext (B.backward_forward p.1.2 p.2.2)) (Subtype.ext (B.source p.1.1 p.2.1 p.1.2 p.2.2).2.2)
  right_inv y := Subtype.ext (B.forward_backward y.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro p
    let g (v : (f ⁻¹' {a}) × Icc a b) : Y × ℝ := (v.1.1,v.2.1)
    have cg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have df : ContinuousAt B.forward (g p) := (B.forward_smooth p.1.2 p.2.2).continuousAt
    exact df.comp cg.continuousAt
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (B.backward_smooth sf y.2).continuousAt.comp continuous_subtype_val.continuousAt
    · exact (sf.continuous.comp continuous_subtype_val).subtype_mk _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinRegularBandProduct.cylinder
