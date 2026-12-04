import TwoAxisHelicoid.PaperPhysicalSheetBandCover
import TwoAxisHelicoid.OrderedCoverMonodromy
import Mathlib.Topology.SeparatedMap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Two continuations on the original embedded surface over the same
connected parameter family agree everywhere if they meet, and otherwise
keep the ordering of their original signed heights. -/
theorem physical_normal_tracks_agree_or_keep_order {M I:Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [TopologicalSpace I] [PreconnectedSpace I]
    {Ω:Set ℂ} (op:IsOpen Ω) (X V:ℂ→E3) (Y N:M→E3)
    (embed:IsClosedEmbedding Y) (sx:ContDiffOn ℝ ∞ X Ω) (sv:ContDiffOn ℝ ∞ V Ω) (cn:Continuous N)
    (chart:∀ p:M,let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀ w,⟪fderiv ℝ (Y ∘ e.symm) (e p) w,N p⟫=0)
    {γ:I→ℂ} (cg:Continuous γ) (within:∀ i,γ i∈Ω)
    {u v:I→ℝ} (cu:Continuous u) (cv:Continuous v)
    (hu:∀ i,∃ p:M,X (γ i)+u i • V (γ i)=Y p ∧ ⟪V (γ i),N p⟫≠0)
    (hv:∀ i,∃ p:M,X (γ i)+v i • V (γ i)=Y p ∧ ⟪V (γ i),N p⟫≠0) (i:I) :
    (u i=v i → u=v) ∧ (u i<v i → ∀ j,u j<v j) := by
  classical
  let E:=NormalSheetIncidence Ω X V Y N
  let f:E→ℂ:=fun p=>p.1.1
  let h:E→ℝ:=fun p=>p.1.2.2
  have loc:IsLocalHomeomorph f:=normal_sheet_incidence_is_local_homeomorph op X V Y N sx sv cn chart
  have mk {g:I→ℝ} (cg':Continuous g)
      (hits:∀ i,∃ p:M,X (γ i)+g i • V (γ i)=Y p ∧ ⟪V (γ i),N p⟫≠0):
      ∃ G:I→E,Continuous G ∧ ∀ z,f (G z)=γ z ∧ h (G z)=g z := by
    choose p eq angle using hits
    have cpos:Continuous (fun i=>X (γ i)+g i • V (γ i)):=
      (sx.continuousOn.comp_continuous cg within).add (cg'.smul (sv.continuousOn.comp_continuous cg within))
    have cp:Continuous p:=embed.isEmbedding.continuous_iff.mpr (cpos.congr eq)
    let G (i:I):E:=⟨(γ i,p i,g i),within i,eq i,angle i⟩
    exact ⟨G,(cg.prodMk (cp.prodMk cg')).subtype_mk _,fun _=>⟨rfl,rfl⟩⟩
  obtain ⟨G,cG,gG⟩:=mk cu hu
  obtain ⟨H,cH,gH⟩:=mk cv hv
  have unique {t:I} (meet:u t=v t):u=v := by
    have proj : f ∘ G=f ∘ H:=funext fun z=>(gG z).1.trans (gH z).1.symm
    have base:f (G t)=f (H t):=congrFun proj t
    have he:h (G t)=h (H t):=(gG t).2.trans (meet.trans (gH t).2.symm)
    have mat:Y (G t).1.2.1=Y (H t).1.2.1:=by
      rw [←(G t).2.2.1,←(H t).2.2.1]
      change X (f (G t))+h (G t) • V (f (G t))=X (f (H t))+h (H t) • V (f (H t))
      rw [base,he]
    have ge:G t=H t:=Subtype.ext (Prod.ext base (Prod.ext (embed.injective mat) he))
    have all: G=H:=(T2Space.isSeparatedMap f).eq_of_comp_eq loc.isLocallyInjective cG cH proj t ge
    exact funext fun z=>(gG z).2.symm.trans (all ▸ (gH z).2)
  refine ⟨fun eq=>unique eq,?_⟩
  intro lt j
  exact continuous_distinct_real_order cu cv (fun t m=>lt.ne (congrFun (unique m) i)) lt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_normal_tracks_agree_or_keep_order
