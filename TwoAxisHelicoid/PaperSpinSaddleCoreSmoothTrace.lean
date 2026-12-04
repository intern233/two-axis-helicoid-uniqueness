import TwoAxisHelicoid.PaperSpinSaddleMatchedChartGerms
import TwoAxisHelicoid.PaperSpinSaddleParameterNeighborhoods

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

def spinSaddleRightTrace (H:spinLocalizedMorseBand f w h d ≃ₜ SpinSaddleCylinders I d ⊕ spinLocalizedMorseBand g v j d)
    (F:Y×ℝ→Z×ℝ) (G:Z×ℝ→Y×ℝ) (x:spinLocalizedMorseBand f w h d) : Prop :=
  ∃z:spinLocalizedMorseBand g v j d,H x=Sum.inr z ∧ F x.1=z.1 ∧ G z.1=x.1

theorem spinSaddleSplit_core_trace (ss:s*s=1) (u:spinSaddleClosedCore s a d) :
    let H:=spinSaddleSplitHomeomorph K D L E ss d
    let k:=spinSaddleTimeSign sw s
    ∀ᶠ x in 𝓝 (K.insertCore u),spinSaddleRightTrace H (spinSaddleChartTransfer cy cz sw k) (spinSaddleChartTransfer cz cy sw k) x := by
  let H:=spinSaddleSplitHomeomorph K D L E ss d
  let k:=spinSaddleTimeSign sw s
  let F:=spinSaddleChartTransfer cy cz sw k
  let G:=spinSaddleChartTransfer cz cy sw k
  let q:=K.insert D d
  let P:=spinSaddleRightTrace H F G
  change ∀ᶠ x in 𝓝 (K.insertCore u),P x
  apply spinClosedSurjection_eventually (q:=q) (K.insert_continuous D d).isClosedMap (K.insert_surjective D d)
  intro p qp
  rcases p with p|⟨p,t⟩
  · rw [nhds_inl,eventually_map]
    filter_upwards with b
    refine ⟨L.insertCore (spinSaddleNormalizeCore sw ss b),spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inl b),?_⟩
    exact spinSaddleChartTransfer_insertCore K L ss b
  · change K.insertOutside D (p,t)=K.insertCore u at qp
    have sn:s≠0:=by intro eq;rw [eq,zero_mul] at ss;exact zero_ne_one ss
    obtain ⟨_,n,last,px,_⟩:=(K.insert_seam D sn u (p,t)).mp qp.symm
    change p=Sum.inr (n,spinSaddleCutEndpoint last) at px
    subst p
    rw [nhds_inr,eventually_map]
    apply spinSaddleOutside_near_arc
    let u0:=spinSaddleCutEndpoint last
    have germ0:=spinSaddleChartTransfer_arcGerm K D L E ss n last
    have gv:=continuous_subtype_val.continuousAt (x:=u0) |>.eventually germ0
    filter_upwards [gv] with b hb
    intro t'
    let z:=L.insertOutside E (spinSaddleTargetStrip sw ss ((n,b),t'))
    refine ⟨z,spinSaddleSplitHomeomorph_on_pieces K D L E ss d (Sum.inr (Sum.inr (n,b),t')),?_⟩
    have matchb:=hb (t':ℝ)
    have eD:=D.arc_value n b
    have eE:=E.arc_value n b
    change F ((D.outside (Sum.inr (n,b))).1,t'.1)=((E.outside (Sum.inr (n,b))).1,k*t'.1) ∧ G ((E.outside (Sum.inr (n,b))).1,k*t'.1)=((D.outside (Sum.inr (n,b))).1,t'.1)
    rw [eD,eE]
    exact matchb
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSaddleSplit_core_trace
