import TwoAxisHelicoid.PaperSpinSaddleCoreSmoothTrace
import TwoAxisHelicoid.PaperSpinSurfaceArcAmbientParameter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Complex Metric Filter Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "RI" => ModelWithCorners.prod Rp 𝓘(ℝ)

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
  {f w:Y→ℝ} {g v:Z→ℝ} {h j s a d:ℝ} {cy:PartialDiffeomorph Rp Rp Y ℂ ∞} {cz:PartialDiffeomorph Rp Rp Z ℂ ∞}
  {I:Type} {sw:Bool} (K:SpinSaddleCutData f w h s a cy) (D:SpinSaddleExteriorCoordinates f h a cy sw I)
  (L:SpinSaddleCutData g v j 1 a cz) (E:SpinSaddleExteriorCoordinates g j a cz true Empty)
variable [T2Space Y] [T2Space Z] [Finite I]

def SpinSaddleRightSmoothAt (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (x:spinLocalizedMorseBand f w h d) : Prop :=
  ∃ (z:spinLocalizedMorseBand g v j d) (F:Y×ℝ→Z×ℝ) (G:Z×ℝ→Y×ℝ),
    H x=Sum.inr z ∧ ContMDiffAt RI RI ∞ F x.1 ∧ ContMDiffAt RI RI ∞ G z.1 ∧ ∀ᶠ y in 𝓝 x,spinSaddleRightTrace H F G y

theorem spinSaddleSplit_core_smooth (ss:s*s=1) (u:spinSaddleClosedCore s a d) :
    SpinSaddleRightSmoothAt (spinSaddleSplitHomeomorph K D L E ss d) (K.insertCore u) := by
  let N:=spinSaddleNormalizeCore (a:=a) (d:=d) sw ss
  let k:=spinSaddleTimeSign sw s
  have wt:u.1.1∈cy.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) u.2.1)
  have zt:(N u).1.1∈cz.target:=L.disk (spinMorseSquare_into_disk (by linarith [L.room] : 2*(3*a)<L.R) (N u).2.1)
  refine ⟨L.insertCore (N u),spinSaddleChartTransfer cy cz sw k,spinSaddleChartTransfer cz cy sw k,
    spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inl u),?_,?_,spinSaddleSplit_core_trace K D L E ss u⟩
  · apply spinSaddleChartTransfer_smooth _ _ _ (cy.map_target wt)
    change spinSaddleCoordinateOrder sw (cy (cy.symm u.1.1))∈cz.target
    rw [spinMorsePartial_right_inv cy wt]
    exact zt
  · apply spinSaddleChartTransfer_smooth _ _ _ (cz.map_target zt)
    change spinSaddleCoordinateOrder sw (cz (cz.symm (N u).1.1))∈cy.target
    rw [spinMorsePartial_right_inv cz zt]
    change spinSaddleCoordinateOrder sw (spinSaddleCoordinateOrder sw u.1.1)∈cy.target
    rwa [spinSaddleCoordinateOrder_involutive sw]

theorem spinSaddleSplit_strip_smooth [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    (ss:s*s=1) (n:Bool) (b:Icc (0:ℝ) 1) (t:Icc (-d) d) :
    SpinSaddleRightSmoothAt (spinSaddleSplitHomeomorph K D L E ss d) (K.insertOutside D (Sum.inr (n,b),t)) := by
  let x:=K.insertOutside D (Sum.inr (n,b),t)
  by_cases core:∃u:spinSaddleClosedCore s a d,K.insertCore u=x
  · obtain ⟨u,hx⟩:=core
    change SpinSaddleRightSmoothAt _ x
    rw [←hx]
    exact spinSaddleSplit_core_smooth K D L E ss u
  let p:=(D.arcs n).path
  let q:=(E.arcs n).path
  let k:=spinSaddleTimeSign sw s
  let H:=spinSaddleSplitHomeomorph K D L E ss d
  let z:=L.insertOutside E (spinSaddleTargetStrip sw ss ((n,b),t))
  have zx:H x=Sum.inr z:=spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inr (Sum.inr (n,b),t))
  have ps:= (D.arcs n).regular b.1 b.2
  have qs:= (E.arcs n).regular b.1 b.2
  obtain ⟨u,su,pu⟩:=spinSurfaceArc_ambient_parameter ps
  obtain ⟨v',sv,qv⟩:=spinSurfaceArc_ambient_parameter qs
  have ub:u (p b)=b:=pu.self_of_nhds
  have vb:v' (q b)=b:=qv.self_of_nhds
  let F (y:Y×ℝ):=(q (u y.1),k*y.2)
  let G (z:Z×ℝ):=(p (v' z.1),k*z.2)
  have xbase:x.1.1=p b:=D.arc_value n b
  have zbase:z.1.1=q b:=E.arc_value n b
  refine ⟨z,F,G,zx,?_,?_,?_⟩
  · have sm:ContMDiffAt 𝓘(ℝ) Rp ∞ q (u x.1.1):=by rw [xbase,ub];exact qs.smooth
    have us:ContMDiffAt Rp 𝓘(ℝ) ∞ u x.1.1:=xbase ▸ su
    exact (sm.comp x.1 (us.comp x.1 contMDiffAt_fst)).prodMk (contMDiffAt_const.mul contMDiffAt_snd)
  · have sm:ContMDiffAt 𝓘(ℝ) Rp ∞ p (v' z.1.1):=by rw [zbase,vb];exact ps.smooth
    have vs:ContMDiffAt Rp 𝓘(ℝ) ∞ v' z.1.1:=zbase ▸ sv
    exact (sm.comp z.1 (vs.comp z.1 contMDiffAt_fst)).prodMk (contMDiffAt_const.mul contMDiffAt_snd)
  · apply spinClosedSurjection_eventually (q:=K.insert D d) (K.insert_continuous D d).isClosedMap (K.insert_surjective D d)
    intro y eq
    rcases y with u'|r
    · exact False.elim (core ⟨u',eq⟩)
    · have hh:r=(Sum.inr (n,b),t):=K.insertOutside_injective D eq
      subst r
      rw [nhds_inr,eventually_map]
      apply spinSaddleOutside_near_arc
      have left:∀ᶠ b':Icc (0:ℝ) 1 in 𝓝 b,u (p b')=b'.1:=continuous_subtype_val.continuousAt.eventually pu
      have right:∀ᶠ b':Icc (0:ℝ) 1 in 𝓝 b,v' (q b')=b'.1:=continuous_subtype_val.continuousAt.eventually qv
      filter_upwards [left,right] with b' ub' vb'
      intro t'
      let zz:=L.insertOutside E (spinSaddleTargetStrip sw ss ((n,b'),t'))
      refine ⟨zz,spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inr (Sum.inr (n,b'),t')),?_,?_⟩
      · change (q (u (D.outside (Sum.inr (n,b'))).1),k*t'.1)=((E.outside (Sum.inr (n,b'))).1,k*t'.1)
        rw [D.arc_value,E.arc_value]
        exact Prod.ext (congrArg q ub') rfl
      · change (p (v' (E.outside (Sum.inr (n,b'))).1),k*(k*t'.1))=((D.outside (Sum.inr (n,b'))).1,t'.1)
        rw [D.arc_value,E.arc_value]
        exact Prod.ext (congrArg p vb') (by rw [←mul_assoc,spinSaddleTimeSign_sq ss sw,one_mul])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleSplit_strip_smooth
