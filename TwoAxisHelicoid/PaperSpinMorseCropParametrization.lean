import TwoAxisHelicoid.PaperSpinMorseModelTruncation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Manifold
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f:Y→ℝ} {h d D:ℝ}
  (P:SpinMorseBandPicture f h D) (dp:0<d) (dD:d≤D)

def SpinMorseBandPicture.cropInsert (q:SpinMorseModelParameter P.kind P.index d) : spinPhysicalMorseBand f h d :=
  let e:=spinMorseModelInclude P.kind P.index dp dD
  let y:=P.parametrization.symm (e q)
  ⟨y.1,by
    have ht:=P.level y
    have yy:P.parametrization y=e q:=P.parametrization.apply_symm_apply _
    rw [yy] at ht
    change |f y.1-h|≤d
    rw [←ht]
    exact (spinMorseModelInclude_range P.kind P.index P.sign_sq dp dD _).mp (mem_range_self q)⟩

theorem SpinMorseBandPicture.cropInsert_continuous : Continuous (P.cropInsert dp dD) := by
  exact ((continuous_subtype_val.comp P.parametrization.symm.continuous).comp (spinMorseModelInclude_continuous P.kind P.index dp dD)).subtype_mk _

theorem SpinMorseBandPicture.cropInsert_injective : Injective (P.cropInsert dp dD) := by
  intro x y eq
  apply spinMorseModelInclude_injective P.kind P.index dp dD
  apply P.parametrization.symm.injective
  apply Subtype.ext
  exact congrArg (fun z:spinPhysicalMorseBand f h d=>z.1) eq

theorem SpinMorseBandPicture.cropInsert_surjective : Surjective (P.cropInsert dp dD) := by
  intro y
  let v:spinPhysicalMorseBand f h D:=⟨y.1,y.2.trans dD⟩
  let q:=P.parametrization v
  have small:|P.kind.read P.sign q|≤d:=by rw [show P.kind.read P.sign q=f y.1-h from P.level v];exact y.2
  obtain ⟨b,bq⟩:=(spinMorseModelInclude_range P.kind P.index P.sign_sq dp dD q).mpr small
  exact ⟨b,Subtype.ext (congrArg (fun z:spinPhysicalMorseBand f h D=>z.1) ((congrArg P.parametrization.symm bq).trans (P.parametrization.symm_apply_apply v)))⟩

def SpinMorseBandPicture.cropHomeomorph [T2Space Y] :
    SpinMorseModelParameter P.kind P.index d ≃ₜ spinPhysicalMorseBand f h d :=
  let _ : Finite P.index:=P.finite_index
  let _ : CompactSpace (P.kind.region d):=isCompact_iff_compactSpace.mp (spinMorsePlane_compact P.kind (fun eq=>dD.trans_lt (P.small_saddle eq)))
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ ⟨P.cropInsert_injective dp dD,P.cropInsert_surjective dp dD⟩) (P.cropInsert_continuous dp dD)

theorem SpinMorseBandPicture.cropHomeomorph_level [T2Space Y] (q:SpinMorseModelParameter P.kind P.index d) :
    f ((P.cropHomeomorph dp dD q).1)-h=P.kind.read P.sign q := by
  let v:=P.parametrization.symm (spinMorseModelInclude P.kind P.index dp dD q)
  have eq:=P.level v
  change f v.1-h=P.kind.read P.sign q
  rw [←eq,show P.parametrization v=spinMorseModelInclude P.kind P.index dp dD q from P.parametrization.apply_symm_apply _,spinMorseModelInclude_height]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseBandPicture.cropHomeomorph
