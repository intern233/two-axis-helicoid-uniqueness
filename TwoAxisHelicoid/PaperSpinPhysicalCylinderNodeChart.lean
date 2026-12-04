import TwoAxisHelicoid.PaperSpinMorseAnnularCoordinateDomain
import TwoAxisHelicoid.PaperSpinPolarPatchGerms
import TwoAxisHelicoid.PaperSpinOpenImagedCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [Nonempty Y] [T2Space Y]
  {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S) (T:S.Interval)

theorem SpinMorseModelAssembly.cylinderNodeChart (i:(A.chart T).index):
    ∃c:PartialDiffeomorph Rp Rp Y ℂ ∞,c.target=spinMorseAnnularOpen (T.width+A.margin T) ∧
      ∀(q:OrientationCircle)(r:Icc (-T.width) T.width),
        c.symm (spinCylinderPuncturedPlane (q,r.1)).1=A.realize ⟨T,Sum.inl (⟨i,q⟩,r)⟩:=by
  let P:=A.chart T
  let D:=T.width+A.margin T
  have dd:T.width<D:=lt_add_of_pos_right _ (A.positive T)
  let U:=spinMorseAnnularOpen D
  let C:=spinMorseAnnularHomeo D
  let H:=P.parametrization
  let j (z:U):=H.symm (Sum.inl (spinMorseAnnularCylSlot i (C.symm z)))
  have op:Topology.IsOpenEmbedding j:=H.symm.isOpenEmbedding.comp (Topology.IsOpenEmbedding.inl.comp ((spinMorseAnnularCylSlot_open i D).comp C.symm.isOpenEmbedding))
  have co (z:U):H (j z)=Sum.inl (spinMorseAnnularCylSlot i (C.symm z)):=H.apply_symm_apply _
  have interior' (z:U):(j z).1∈interior (spinPhysicalMorseBand S.morse.height T.mid D):=by
    let p:=C.symm z
    have data:=P.level (j z)
    change P.kind.read P.sign (H (j z))=S.morse.height (j z).1-T.mid at data
    rw [co] at data
    change p.2.1=S.morse.height (j z).1-T.mid at data
    let O:Set Y:={q | |S.morse.height q-T.mid|<D}
    have oo:IsOpen O:=isOpen_lt (S.morse.smooth.continuous.sub continuous_const).abs continuous_const
    have sub:O⊆spinPhysicalMorseBand S.morse.height T.mid D:=fun q h=>show |S.morse.height q-T.mid|≤D from (show |S.morse.height q-T.mid|<D from h).le
    apply interior_maximal sub oo
    change |S.morse.height (j z).1-T.mid|<D
    rw [←data];exact abs_lt.mpr p.2.2
  have recovery (z:U) (id:P.index) (θ:ℝ) (v:Icc (-D) D) (e:H (j z)=Sum.inl (⟨id,(θ:OrientationCircle)⟩,v)):spinLogPolarExp (θ,v.1)=z.1:=by
    let p:=C.symm z
    have match':=Sum.inl.inj (e.symm.trans (co z))
    have eq:spinCylinderProjection (θ,v.1)=(p.1,p.2.1):=Prod.ext (congrArg (fun x:SpinSaddleCylinders P.index D=>x.1.2) match') (congrArg (fun x:SpinSaddleCylinders P.index D=>x.2.1) match')
    have val:(C p).1=z.1:=congrArg Subtype.val (C.apply_symm_apply z)
    rw [←spinCylinderPuncturedPlane_projection,eq];exact val
  have germs (z:U):∃ (F:Y→ℂ) (G:ℂ→Y),ContMDiffAt Rp Rp ∞ F (j z).1 ∧ ContMDiffAt Rp Rp ∞ G z.1 ∧
      ∀ᶠ q in 𝓝 z,F (j q).1=q.1 ∧ G q.1=(j q).1:=by
    rcases P.smooth (j z) with p|⟨b,F,G,e,_⟩
    · exact spinCylinder_patch_to_polar j op.continuous z p recovery
    · change H (j z)=Sum.inr _ at e
      rw [co] at e;cases e
  obtain ⟨c,ct,_,act⟩:=spin_open_imaged_coordinates (spinMorseAnnularOpen_open D) j op.isEmbedding op.isOpen_range interior' germs
  refine ⟨c,ct,?_⟩
  intro q r
  let p:OrientationCircle×Ioo (-D) D:=(q,⟨r.1,(neg_lt_neg dd).trans_le r.2.1,r.2.2.trans_lt dd⟩)
  have map:=act (C p)
  change c.symm (C p).1=(H.symm (Sum.inl (spinMorseAnnularCylSlot i (C.symm (C p))))).1 at map
  rw [C.symm_apply_apply] at map
  exact map
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.cylinderNodeChart
