import TwoAxisHelicoid.PaperSpinDefiniteDiskComponents
import TwoAxisHelicoid.PaperSpinPhysicalModelCriterion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Filter Topology Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)
local notation "RR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  {f w:Y→ℝ} {h s a d:ℝ} {c:PartialDiffeomorph Rp Rp Y ℂ ∞} (K:SpinDefiniteCutData f w h s a c)
  {I:Type} [Finite I] (D:SpinMorseLevelCircles ((f ⁻¹' {h}) \ c.source) I) (B:SpinCriticalBandMotion f w h)
  (sf:ContMDiff Rp 𝓘(ℝ) ∞ f) (dp:0<d) (small:d≤a^2) (dr:d≤B.radius)

def spinDefinitePhysicalComponents : spinPhysicalMorseBand f h d ≃ₜ SpinSaddleCylinders I d ⊕ closedBall (0:ℂ) (Real.sqrt d) :=
  ((K.components D dp small).trans (B.restrictedHomeomorph sf dp dr)).symm

theorem spinDefinitePhysical_disk_smooth (z:closedBall (0:ℂ) (Real.sqrt d)) :
    let H:=spinDefinitePhysicalComponents K D B sf dp small dr
    SpinPhysicalRightPatch _ _ _ _ H (H.symm (Sum.inr z)) := by
  let b:=B.restrict dp dr
  let A:=B.restrictedHomeomorph sf dp dr
  let H:=spinDefinitePhysicalComponents K D B sf dp small dr
  let F (y:Y):=c (b.backward y).1
  let G (u:ℂ):=b.forward (c.symm u,s*‖u‖^2)
  have build (u:closedBall (0:ℂ) (Real.sqrt d)):(H.symm (Sum.inr u)).1=G u.1:=rfl
  have read (u:closedBall (0:ℂ) (Real.sqrt d)):b.backward (G u.1)=(c.symm u.1,s*‖u.1‖^2):=
    congrArg Subtype.val (A.symm_apply_apply (K.diskInsert dp small u))
  apply spinPhysicalRightPatch_of_parameter H z F G build
  · intro u
    change c (b.backward (G u.1)).1=u.1
    rw [read]
    exact c.right_inv (K.disk_ok dp small u.2).1
  · have gy:G z.1∈spinPhysicalMorseBand f h d:=build z ▸ (H.symm (Sum.inr z)).2
    have ys:(b.backward (G z.1)).1∈c.source:=by rw [read];exact c.map_target (K.disk_ok dp small z.2).1
    exact (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds ys)).comp (G z.1) (contMDiffAt_fst.comp _ (b.backward_smooth sf gy))
  · have ok:= K.disk_ok dp small z.2
    have co:ContMDiffAt Rp Rp ∞ c.symm z.1:=c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds ok.1)
    have n2:ContDiff ℝ ∞ (fun z:ℂ=>‖z‖^2):=by
      have eq:(fun z:ℂ=>‖z‖^2)=fun z=>z.re^2+z.im^2:=funext (fun z=>by rw [Complex.sq_norm,Complex.normSq_apply];ring)
      rw [eq];exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    let P (u:ℂ):=(c.symm u,s*‖u‖^2)
    have sp:ContMDiffAt Rp RI ∞ P z.1:=co.prodMk (contMDiffAt_const.mul n2.contMDiff.contMDiffAt)
    have bb:ContMDiffAt RI Rp ∞ b.forward (P z.1):=b.forward_smooth (K.diskInsert dp small z).2
    exact bb.comp z.1 sp

theorem spinDefinitePhysical_circle_smooth [IsManifold 𝓘(ℂ) ω Y] (i:I) (q:OrientationCircle) (t:Icc (-d) d) :
    let H:=spinDefinitePhysicalComponents K D B sf dp small dr
    SpinPhysicalCirclePatch _ _ _ _ H (H.symm (Sum.inl (⟨i,q⟩,t))) := by
  obtain ⟨θ,rfl⟩:=QuotientAddGroup.mk_surjective q
  let p:=circleRealParameter (D.circles i).curve.map
  have sr:SmoothRegularSurfaceGerm p θ:=⟨(D.circles i).smooth _,(D.circles i).curve.regular _⟩
  obtain ⟨u,su,pu⟩:=spinSurfaceArc_ambient_parameter sr
  let b:=B.restrict dp dr
  let A:=B.restrictedHomeomorph sf dp dr
  let H:=spinDefinitePhysicalComponents K D B sf dp small dr
  let F (y:Y):=(u (b.backward y).1,(b.backward y).2)
  let G (u:ℝ×ℝ):=b.forward (p u.1,u.2)
  have ip (r:ℝ) (e:Icc (-d) d):(K.cylinderInsert D (⟨i,(r:OrientationCircle)⟩,e)).1=(p r,e.1):=Prod.ext (D.value i _) rfl
  have ins (r:ℝ) (e:Icc (-d) d):(p r,e.1)∈spinLocalizedMorseBand f w h d:=ip r e ▸ (K.cylinderInsert D (⟨i,(r:OrientationCircle)⟩,e)).2
  have build (r:ℝ) (e:Icc (-d) d):(H.symm (Sum.inl (⟨i,(r:OrientationCircle)⟩,e))).1=G (r,e.1):=congrArg b.forward (ip r e)
  have inverse (r:ℝ) (e:Icc (-d) d):b.backward (G (r,e.1))=(p r,e.1):=
    congrArg Subtype.val (A.symm_apply_apply (⟨(p r,e.1),ins r e⟩:spinLocalizedMorseBand f w h d))
  apply spinPhysicalCirclePatch_of_parameter H i θ t F G build
  · filter_upwards [pu] with r hr
    intro e
    change (u (b.backward (G (r,e.1))).1,(b.backward (G (r,e.1))).2)=(r,e.1)
    rw [inverse]
    exact Prod.ext hr rfl
  · have yy:G (θ,t.1)∈spinPhysicalMorseBand f h d:=build θ t ▸ (H.symm (Sum.inl (⟨i,(θ:OrientationCircle)⟩,t))).2
    have eq:(b.backward (G (θ,t.1))).1=p θ:=congrArg Prod.fst (inverse θ t)
    have us:ContMDiffAt Rp 𝓘(ℝ) ∞ u (b.backward (G (θ,t.1))).1:=eq ▸ su
    exact ((us.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd).comp (G (θ,t.1)) (b.backward_smooth sf yy)
  · let P (u:ℝ×ℝ):=(p u.1,u.2)
    have sp:ContMDiffAt RR RI ∞ P (θ,t.1):=(sr.smooth.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    have bb:ContMDiffAt RI Rp ∞ b.forward (P (θ,t.1)):=b.forward_smooth (ins θ t)
    exact bb.comp (θ,t.1) sp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDefinitePhysical_disk_smooth
#print axioms TwoAxisHelicoid.Paper.spinDefinitePhysical_circle_smooth
