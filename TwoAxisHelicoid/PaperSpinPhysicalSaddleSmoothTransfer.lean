import TwoAxisHelicoid.PaperSpinPhysicalSaddlePatchTypes

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric Filter Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j d:ℝ} {I:Type}
  (B:SpinCriticalBandMotion f w h) (Q:SpinCriticalBandMotion g v j)
  (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) (sg:ContMDiff Rp 𝓘(ℝ) ∞ g)
  (dp:0<d) (bs:d≤B.radius) (qs:d≤Q.radius)
  (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)

theorem spinSaddleUnlocalize_right_smooth (x:spinPhysicalMorseBand f h d) :
    let A:=B.restrictedHomeomorph sf dp bs
    let C:=Q.restrictedHomeomorph sg dp qs
    SpinSaddleRightSmoothAt H (A.symm x) →
    SpinPhysicalRightPatch _ _ _ _ (spinSaddleUnlocalize H A C) x := by
  let b:=B.restrict dp bs
  let q:=Q.restrict dp qs
  let A:=B.restrictedHomeomorph sf dp bs
  let C:=Q.restrictedHomeomorph sg dp qs
  change SpinSaddleRightSmoothAt H (A.symm x) → SpinPhysicalRightPatch _ _ _ _ (spinSaddleUnlocalize H A C) x
  rintro ⟨z,F,G,hx,sF,sG,tr⟩
  obtain ⟨u,yu,fy,gu⟩:=tr.self_of_nhds
  have eq:u=z:=Sum.inr.inj (yu.symm.trans hx)
  subst u
  have qz:q.backward (C z).1=z.1:=congrArg Subtype.val (C.symm_apply_apply z)
  refine ⟨C z,q.forward ∘ F ∘ b.backward,b.forward ∘ G ∘ q.backward,spinUnlocalize_right_apply H A C x hx,?_,?_,?_⟩
  · have dd:ContMDiffAt RI Rp ∞ q.forward (F (b.backward x.1)):=fy ▸ q.forward_smooth z.2
    exact dd.comp x.1 (sF.comp x.1 (b.backward_smooth sf x.2))
  · have gg:ContMDiffAt RI RI ∞ G (q.backward (C z).1):=qz ▸ sG
    have vv:G (q.backward (C z).1)=(A.symm x).1:=qz ▸ gu
    have mm:ContMDiffAt RI Rp ∞ b.forward (G (q.backward (C z).1)):=vv ▸ b.forward_smooth (A.symm x).2
    exact mm.comp (C z).1 (gg.comp (C z).1 (q.backward_smooth sg (C z).2))
  · have ev:A.symm ⁻¹' {y|spinSaddleRightTrace H F G y}∈𝓝 x:=A.symm.continuous.continuousAt tr
    filter_upwards [ev] with y hy
    obtain ⟨u,eqU,fu,gv⟩:=hy
    refine ⟨C u,spinUnlocalize_right_apply H A C y eqU,?_,?_⟩
    · exact congrArg q.forward fu
    · have inv:q.backward (C u).1=u.1:=congrArg Subtype.val (C.symm_apply_apply u)
      change b.forward (G (q.backward (C u).1))=y.1
      rw [inv,gv]
      exact congrArg Subtype.val (A.apply_symm_apply y)

theorem spinSaddleUnlocalize_left_smooth (x:spinPhysicalMorseBand f h d) :
    let A:=B.restrictedHomeomorph sf dp bs
    let C:=Q.restrictedHomeomorph sg dp qs
    SpinSaddleLeftSmoothAt H (A.symm x) →
    SpinPhysicalCirclePatch _ _ _ _ (spinSaddleUnlocalize H A C) x := by
  let b:=B.restrict dp bs
  let A:=B.restrictedHomeomorph sf dp bs
  let C:=Q.restrictedHomeomorph sg dp qs
  change SpinSaddleLeftSmoothAt H (A.symm x) → SpinPhysicalCirclePatch _ _ _ _ (spinSaddleUnlocalize H A C) x
  rintro ⟨i,θ,t,F,G,hx,fx,sF,sG,tr⟩
  obtain ⟨r,e,_,fr,gr⟩:=tr.self_of_nhds
  have eq:(r,e.1)=(θ,t.1):=fr.symm.trans fx
  have gx:G (θ,t.1)=(A.symm x).1:=eq ▸ gr
  refine ⟨i,θ,t,F ∘ b.backward,b.forward ∘ G,spinUnlocalize_left_apply H A C x hx,fx,
    sF.comp x.1 (b.backward_smooth sf x.2),?_,?_⟩
  · have mm:ContMDiffAt RI Rp ∞ b.forward (G (θ,t.1)):=gx ▸ b.forward_smooth (A.symm x).2
    exact mm.comp _ sG
  · have ev:A.symm ⁻¹' {y|spinSaddleLeftTrace H F G i y}∈𝓝 x:=A.symm.continuous.continuousAt tr
    filter_upwards [ev] with y hy
    obtain ⟨r,e,eq,fr,gr⟩:=hy
    refine ⟨r,e,spinUnlocalize_left_apply H A C y eq,fr,?_⟩
    exact (congrArg b.forward gr).trans (congrArg Subtype.val (A.apply_symm_apply y))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleUnlocalize_right_smooth
#print axioms TwoAxisHelicoid.Paper.spinSaddleUnlocalize_left_smooth
