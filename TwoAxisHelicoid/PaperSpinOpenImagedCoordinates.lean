import TwoAxisHelicoid.PaperSpinSmoothOpenSubsetChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [Nonempty Y]

theorem spin_open_imaged_coordinates {A:Set Y} {U:Set ℂ} (ou:IsOpen U) (j:U→A)
    (emb:Topology.IsEmbedding j) (op:IsOpen (range j)) (inside:∀u:U,(j u).1∈interior A)
    (smooth:∀u:U,∃ (F:Y→ℂ) (G:ℂ→Y),ContMDiffAt Rp Rp ∞ F (j u).1 ∧ ContMDiffAt Rp Rp ∞ G u.1 ∧
      ∀ᶠ z in 𝓝 u,F (j z).1=z.1 ∧ G z.1=(j z).1):
    ∃c:PartialDiffeomorph Rp Rp Y ℂ ∞,c.target=U ∧ c.source=range (fun z:U=>(j z).1) ∧ ∀z:U,c.symm z.1=(j z).1:=by
  let W:=range (fun z:U=>(j z).1)
  let e:U≃ₜW:=(IsEmbedding.subtypeVal.comp emb).toHomeomorph
  have wo:IsOpen W:=by
    change IsOpen (range (Subtype.val ∘ j))
    rw [range_comp];apply spinOpenSubset_image_in_interior op
    rintro _ ⟨p,rfl⟩;exact inside p
  have fw (p:U):∃G:ℂ→Y,ContMDiffAt Rp Rp ∞ G p.1 ∧ ∀ᶠ q in 𝓝 p,(e q).1=G q.1:=by
    obtain ⟨_,G,_,sg,tr⟩:=smooth p;exact ⟨G,sg,tr.mono (fun _ h=>h.2.symm)⟩
  have bw (y:W):∃F:Y→ℂ,ContMDiffAt Rp Rp ∞ F y.1 ∧ ∀ᶠ x in 𝓝 y,(e.symm x).1=F x.1:=by
    obtain ⟨p,rfl⟩:=e.surjective y
    obtain ⟨F,_,sf,_,tr⟩:=smooth p
    refine ⟨F,sf,?_⟩
    have h:∀ᶠ q in 𝓝 (e.symm (e p)),F (e q).1=q.1:=by rw [e.symm_apply_apply];exact tr.mono fun _ z=>z.1
    filter_upwards [e.symm.continuous.continuousAt h] with x hx
    change F (e (e.symm x)).1=(e.symm x).1 at hx
    rwa [e.apply_symm_apply,eq_comm] at hx
  let c:=spinOpenGermChart ou wo e fw bw
  exact ⟨c.symm,rfl,rfl,fun z=>spinSubsetExtend_apply (fun q=>(e q).1) z⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_open_imaged_coordinates
