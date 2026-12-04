import TwoAxisHelicoid.PaperSpinSmoothOpenSubsetChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y]
variable {A:Set Y} {C U:Set ℂ} {I:Type} {d:ℝ} (H:A≃ₜ SpinSaddleCylinders I d ⊕ C)
  (ou:IsOpen U) (inc:U⊆C)

def spinRightChartInsert (p:U):A:=H.symm (Sum.inr (inclusion inc p))

theorem spinRightChartInsert_embedding:Topology.IsEmbedding (spinRightChartInsert H inc):=
  H.symm.isEmbedding.comp (Topology.IsOpenEmbedding.inr.isEmbedding.comp (Topology.IsEmbedding.inclusion inc))

include ou in
theorem spinRightChartInsert_open:IsOpen (range (spinRightChartInsert H inc)):=by
  have eq:range (spinRightChartInsert H inc)=H ⁻¹' (Sum.inr '' ((Subtype.val:C→ℂ) ⁻¹' U)):=by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      change H (H.symm (Sum.inr (inclusion inc p)))∈Sum.inr '' ((Subtype.val:C→ℂ) ⁻¹' U)
      rw [H.apply_symm_apply]
      exact ⟨inclusion inc p,p.2,rfl⟩
    · rintro ⟨z,hz,eq⟩
      exact ⟨⟨z.1,hz⟩,H.injective (by change H (H.symm _)=_;rw [H.apply_symm_apply];exact eq)⟩
  rw [eq]
  exact (Topology.IsOpenEmbedding.inr.isOpenMap _ (ou.preimage continuous_subtype_val)).preimage H.continuous

def spinRightChartRead (p:U):Y:=(spinRightChartInsert H inc p).1

theorem spinRightChartRead_embedding:Topology.IsEmbedding (spinRightChartRead H inc):=
  IsEmbedding.subtypeVal.comp (spinRightChartInsert_embedding H inc)

include ou in
theorem spinRightChartRead_open (inside:∀p:U,spinRightChartRead H inc p∈interior A):
    IsOpen (range (spinRightChartRead H inc)):=by
  change IsOpen (range (Subtype.val ∘ spinRightChartInsert H inc))
  rw [Set.range_comp]
  apply spinOpenSubset_image_in_interior (spinRightChartInsert_open H ou inc)
  rintro _ ⟨p,rfl⟩;exact inside p

variable [ChartedSpace ℂ Y] [Nonempty Y]

include ou in
theorem spinPhysical_right_open_chart (inside:∀p:U,spinRightChartRead H inc p∈interior A)
    (patch:∀p:U,SpinPhysicalRightPatch A C d I H (spinRightChartInsert H inc p)):
    ∃c:PartialDiffeomorph Rp Rp Y ℂ ∞,c.source=range (spinRightChartRead H inc) ∧ c.target=U ∧
      ∀p:U,c.symm p.1=spinRightChartRead H inc p:=by
  let W:=range (spinRightChartRead H inc)
  let e:U ≃ₜ W := (spinRightChartRead_embedding H inc).toHomeomorph
  have germ (p:U):∃ (F:Y→ℂ) (G:ℂ→Y),ContMDiffAt Rp Rp ∞ F (e p).1 ∧ ContMDiffAt Rp Rp ∞ G p.1 ∧
      ∀ᶠ q in 𝓝 p,F (e q).1=q.1 ∧ G q.1=(e q).1:=by
    obtain ⟨z,F,G,h,sf,sg,tr⟩:=patch p
    have base (q:U):H (spinRightChartInsert H inc q)=Sum.inr (inclusion inc q):=H.apply_symm_apply _
    have idz:z.1=p.1:=congrArg Subtype.val (Sum.inr.inj (h.symm.trans (base p)))
    refine ⟨F,G,sf,idz ▸ sg,?_⟩
    filter_upwards [(spinRightChartInsert_embedding H inc).continuous.continuousAt tr] with q hq
    obtain ⟨u,hu,fu,gu⟩:=hq
    have xu:u.1=q.1:=congrArg Subtype.val (Sum.inr.inj (hu.symm.trans (base q)))
    exact ⟨fu.trans xu,xu ▸ gu⟩
  have fw (p:U):∃G:ℂ→Y,ContMDiffAt Rp Rp ∞ G p.1 ∧ ∀ᶠ q in 𝓝 p,(e q).1=G q.1:=by
    obtain ⟨_,G,_,sg,tr⟩:=germ p;exact ⟨G,sg,tr.mono (fun _ h=>h.2.symm)⟩
  have bw (y:W):∃F:Y→ℂ,ContMDiffAt Rp Rp ∞ F y.1 ∧ ∀ᶠ x in 𝓝 y,(e.symm x).1=F x.1:=by
    obtain ⟨p,rfl⟩:=e.surjective y
    obtain ⟨F,_,sf,_,tr⟩:=germ p
    refine ⟨F,sf,?_⟩
    have h:∀ᶠ q in 𝓝 (e.symm (e p)),F (e q).1=q.1:=by rw [e.symm_apply_apply];exact tr.mono fun _ z=>z.1
    filter_upwards [e.symm.continuous.continuousAt h] with x hx
    change F (e (e.symm x)).1=(e.symm x).1 at hx
    rwa [e.apply_symm_apply,eq_comm] at hx
  let c:=spinOpenGermChart ou (spinRightChartRead_open H ou inc inside) e fw bw
  refine ⟨c.symm,rfl,rfl,?_⟩
  intro p
  exact spinSubsetExtend_apply (fun q=>(e q).1) p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPhysical_right_open_chart
