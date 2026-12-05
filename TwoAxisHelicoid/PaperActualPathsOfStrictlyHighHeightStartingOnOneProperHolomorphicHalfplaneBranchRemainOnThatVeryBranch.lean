import TwoAxisHelicoid.PaperAMultipleHeightPoleHasAnActualProperHalfPlaneSheetDisjointFromTheEntireMarkedPositiveAxialComponent
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval

/-- A complete material path which keeps its real physical height
strictly high, starts on a prescribed genuine proper branch, and
uses its actual primitive coordinate must end on that same branch. -/
theorem an_actual_material_path_above_a_higher_cutoff_stays_on_its_original_proper_halfplane_inverse
    {M:Type*}[TopologicalSpace M][T2Space M](h:M→ℝ)(H:M→ℂ)(J:ℂ→M)
    {B D:ℝ}(bd:B<D)(loc:IsLocalHomeomorphOn J {w:ℂ|B<w.re})
    (proper:IsProperMap (fun w:{w:ℂ|D≤w.re}=>J w.val))
    (law:∀w:ℂ,B<w.re→h (J w)=w.re ∧ H (J w)=w)
    (γ:C(unitInterval,M))(stay:∀t,D<h (γ t))
    {start:ℂ}(initial:D<start.re)(root:J start=γ 0):
    ∀t,J (H (γ t))=γ t:=by
  let Ω:={w:ℂ|D<w.re}
  let V:={w:ℂ|D≤w.re}
  let closedRange:=range (fun w:V=>J w.val)
  let openRange:=range (fun w:Ω=>J w.val)
  have cl:IsClosed closedRange:=proper.isClosedMap.isClosed_range
  have oo:IsOpen Ω:=isOpen_lt continuous_const Complex.continuous_re
  have rank:IsLocalHomeomorphOn J Ω:=loc.mono (fun w hw=>bd.trans hw)
  have op:IsOpen openRange:=(local_homeomorph_on_open_domain oo rank).isOpenMap.isOpen_range
  have eq:γ ⁻¹' closedRange=γ ⁻¹' openRange:=by
    ext t
    constructor
    · rintro ⟨w,eq⟩
      change J w.val=γ t at eq
      have a:=law w.val (bd.trans_le w.property)
      have wh:D<w.val.re:=by rw [←a.1,eq];exact stay t
      exact ⟨⟨w.val,wh⟩,eq⟩
    · rintro ⟨w,eq⟩;exact ⟨⟨w.val,(show D<w.val.re from w.property).le⟩,eq⟩
  have iscl:IsClopen (γ ⁻¹' closedRange):=⟨cl.preimage γ.continuous,eq ▸ op.preimage γ.continuous⟩
  have z:(0:unitInterval)∈γ ⁻¹' closedRange:=⟨⟨start,initial.le⟩,root⟩
  have all:=iscl.eq_univ ⟨_,z⟩
  intro t
  obtain ⟨v,ev⟩:=(show t∈γ ⁻¹' closedRange from all ▸ mem_univ _)
  change J v.val=γ t at ev
  rw [←ev,(law v.val (bd.trans_le v.property)).2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_material_path_above_a_higher_cutoff_stays_on_its_original_proper_halfplane_inverse
