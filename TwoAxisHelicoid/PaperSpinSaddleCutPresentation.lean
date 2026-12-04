import TwoAxisHelicoid.PaperSpinSaddleClosedPieces

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f w:Y→ℝ} {h s a:ℝ}
  {c:PartialDiffeomorph Rp Rp Y ℂ ∞} {I:Type} {sw:Bool}

abbrev SpinSaddlePieceParameters (s a d:ℝ) (I:Type) :=
  (spinSaddleClosedCore s a d) ⊕ (SpinMorseExteriorParameters I × Icc (-d) d)

variable (K:SpinSaddleCutData f w h s a c) (D:SpinSaddleExteriorCoordinates f h a c sw I)

def SpinSaddleCutData.insertCore {d:ℝ} (v:spinSaddleClosedCore s a d) : spinLocalizedMorseBand f w h d :=
  let z:=v.1.1
  let ok:z∈c.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) v.2.1)
  let y:=c.symm z
  let src:y∈c.source:=c.map_target ok
  ⟨(y,v.1.2),v.2.2.1,by
    change f y=h+w y*v.1.2
    have cz:c y=z:=c.right_inv ok
    rw [K.quadratic _ src,K.local_weight _ src,cz,v.2.2.2]⟩

def SpinSaddleCutData.insertOutside {d:ℝ} (v:SpinMorseExteriorParameters I × Icc (-d) d) :
    spinLocalizedMorseBand f w h d :=
  let y:=D.outside v.1
  ⟨(y.1,v.2.1),abs_le.mpr v.2.2,by
    change f y.1=h+w y.1*v.2.1
    rw [K.zero _ y.2.2,zero_mul,add_zero]
    exact y.2.1⟩

def SpinSaddleCutData.insert (d:ℝ) : SpinSaddlePieceParameters s a d I→spinLocalizedMorseBand f w h d :=
  Sum.elim K.insertCore (K.insertOutside D)

theorem SpinSaddleCutData.insert_continuous (d:ℝ) : Continuous (K.insert D d) := by
  apply Continuous.sumElim
  · apply Continuous.subtype_mk
    apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
    apply continuous_iff_continuousAt.mpr
    intro v
    have ok:v.1.1∈c.target:=K.disk (spinMorseSquare_into_disk (by linarith [K.room] : 2*(3*a)<K.R) v.2.1)
    let g (u:spinSaddleClosedCore s a d):=u.1.1
    have cv:Continuous g:=continuous_fst.comp continuous_subtype_val
    have dv:ContinuousAt c.symm (g v):=c.symm.toOpenPartialHomeomorph.continuousAt ok
    exact dv.comp cv.continuousAt
  · exact (((continuous_subtype_val.comp D.outside.continuous).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem SpinSaddleCutData.insert_surjective (d:ℝ) : Surjective (K.insert D d) := by
  intro u
  let y:=u.1.1
  let t:=u.1.2
  by_cases core:y∈c.source ∧ spinMorseCrossRadius (c y)≤3*a
  · have eq:s*((c y).re^2-(c y).im^2)=spinMorseBlockWeight a (c y)*t:=by
      have eq:f y=h+w y*t:=u.2.2
      rw [K.quadratic _ core.1,K.local_weight _ core.1] at eq
      exact add_left_cancel eq
    exact ⟨Sum.inl ⟨(c y,t),core.2,u.2.1,eq⟩,Subtype.ext (Prod.ext (c.left_inv core.1) rfl)⟩
  · have out:y∉spinSaddleCutSquare c a:=fun mem=>core ⟨mem.1,max_le mem.2.1.le mem.2.2.le⟩
    have eq:f y=h:=by
      have eq:f y=h+w y*t:=u.2.2
      simpa only [K.zero _ out,zero_mul,add_zero] using eq
    let v:↥((f ⁻¹' {h}) \ spinSaddleCutSquare c a):=⟨y,eq,out⟩
    exact ⟨Sum.inr (D.outside.symm v,⟨t,abs_le.mp u.2.1⟩),Subtype.ext (Prod.ext (congrArg Subtype.val (D.outside.apply_symm_apply v)) rfl)⟩

theorem SpinSaddleCutData.insert_quotient [T2Space Y] [Finite I] (d:ℝ) :
    IsQuotientMap (K.insert D d) :=
  ((K.insert_continuous D d).isClosedMap).isQuotientMap (K.insert_continuous D d) (K.insert_surjective D d)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSaddleCutData.insert_quotient
