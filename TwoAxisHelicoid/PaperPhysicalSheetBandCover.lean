import TwoAxisHelicoid.PaperMovingHeightBand
import TwoAxisHelicoid.PaperSheetProjectionPullback
import TwoAxisHelicoid.PaperTransverseNormalIncidence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- All actual original intersections lying between two tracked transverse
normal graphs form a proper finite covering over the parameter family.
The material point and the ordering are recovered from the closed embedding. -/
theorem physical_normal_strip_finite_cover {M I:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace I] [T2Space I] {Ω:Set ℂ} (op:IsOpen Ω) (X V:ℂ→E3) (Y N:M→E3)
    (embed:IsClosedEmbedding Y) (sx:ContDiffOn ℝ ∞ X Ω) (sv:ContDiffOn ℝ ∞ V Ω) (cn:Continuous N)
    (chart:∀ p:M,let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀ w,⟪fderiv ℝ (Y ∘ e.symm) (e p) w,N p⟫=0)
    {γ:I→ℂ} (cg:Continuous γ) (within:∀ i,γ i∈Ω)
    {u v:I→ℝ} (cu:Continuous u) (cv:Continuous v) (lt:∀ i,u i<v i)
    (hitU:∀ i,X (γ i)+u i • V (γ i)∈range Y)
    (hitV:∀ i,X (γ i)+v i • V (γ i)∈range Y)
    (angle:∀ i t,t∈Icc (u i) (v i) → ∀ p:M,X (γ i)+t • V (γ i)=Y p → ⟪V (γ i),N p⟫≠0) :
    let D:Set (I×ℝ):={w|w.2∈Icc (u w.1) (v w.1) ∧ X (γ w.1)+w.2 • V (γ w.1)∈range Y}
    let proj:D→I:=fun w=>w.1.1
    IsProperMap proj ∧ IsCoveringMap proj ∧ ∀ i,(proj ⁻¹' {i}).Finite := by
  intro D proj
  let G:=NormalSheetIncidence Ω X V Y N
  let f:G→ℂ:=fun t=>t.1.1
  have lf:IsLocalHomeomorph f:=normal_sheet_incidence_is_local_homeomorph op X V Y N sx sv cn chart
  let P:Set (I×G):={z|γ z.1=f z.2}
  let π:P→I:=fun p=>p.1.1
  let h:P→ℝ:=fun p=>p.1.2.1.2.2
  have lp:IsLocalHomeomorph π:=sheet_projection_pullback_local_homeomorph lf cg
  have ch:Continuous h:=by dsimp [h];fun_prop
  let T (w:I×ℝ):=X (γ w.1)+w.2 • V (γ w.1)
  have cx:Continuous (X ∘ γ):=sx.continuousOn.comp_continuous cg within
  have cm:Continuous (V ∘ γ):=sv.continuousOn.comp_continuous cg within
  have ct:Continuous T:=(cx.comp continuous_fst).add (continuous_snd.smul (cm.comp continuous_fst))
  have proper:IsProperMap proj:=moving_height_band_projection_proper ct embed.isClosed_range cu cv lt
  let mat (w:D):M:=embed.isEmbedding.toHomeomorph.symm ⟨T w.1,w.2.2⟩
  have mt (w:D):T w.1=Y (mat w):=(congrArg Subtype.val (embed.isEmbedding.toHomeomorph.apply_symm_apply ⟨T w.1,w.2.2⟩)).symm
  have cmat:Continuous mat:=embed.isEmbedding.toHomeomorph.symm.continuous.comp
    ((ct.comp continuous_subtype_val).subtype_mk fun w:D=>w.2.2)
  let gs (w:D):G:=⟨(γ w.1.1,mat w,w.1.2),within _,mt w,angle _ _ w.2.1 _ (mt w)⟩
  have cgs:Continuous gs:=((cg.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (cmat.prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  let lift (w:D):P:=⟨(w.1.1,gs w),rfl⟩
  have cl:Continuous lift:=((continuous_fst.comp continuous_subtype_val).prodMk cgs).subtype_mk _
  let lo (i:I):D:=⟨(i,u i),⟨le_rfl,(lt i).le⟩,hitU i⟩
  let hi (i:I):D:=⟨(i,v i),⟨(lt i).le,le_rfl⟩,hitV i⟩
  have clo:Continuous lo:=(continuous_id.prodMk cu).subtype_mk _
  have chi:Continuous hi:=(continuous_id.prodMk cv).subtype_mk _
  have sep : ∀ p q:P,π p=π q → h p=h q → p=q := by
    intro p q pi eq
    have base:f p.1.2=f q.1.2:=p.2.symm.trans ((congrArg γ pi).trans q.2)
    have material:Y p.1.2.1.2.1=Y q.1.2.1.2.1:=by
      rw [←p.1.2.2.2.1,←q.1.2.2.2.1]
      change X (f p.1.2)+h p • V (f p.1.2)=X (f q.1.2)+h q • V (f q.1.2)
      rw [base,eq]
    exact Subtype.ext (Prod.ext pi (Subtype.ext (Prod.ext base (Prod.ext (embed.injective material) eq))))
  let Q : Set P:={p|u (π p)≤h p ∧ h p≤v (π p)}
  have openQ : IsOpen Q := (ordered_transport_band_is_clopen lp ch sep (cl.comp clo) (cl.comp chi)
    (show RightInverse (lift ∘ lo) π from fun _=>rfl) (show RightInverse (lift ∘ hi) π from fun _=>rfl)).2
  have back (p:Q) : (π p.1,h p.1)∈D := by
    refine ⟨p.2,⟨p.1.1.2.1.2.1,?_⟩⟩
    change Y p.1.1.2.1.2.1=X (γ (π p.1))+h p.1 • V (γ (π p.1))
    rw [show γ (π p.1)=f p.1.1.2 from p.1.2]
    exact p.1.1.2.2.2.1.symm
  let H:D ≃ₜ Q := {
    toFun:=fun w=>⟨lift w,w.2.1⟩
    invFun:=fun p=>⟨(π p.1,h p.1),back p⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>Subtype.ext (sep _ _ rfl rfl)
    continuous_toFun:=cl.subtype_mk (fun w:D=>w.2.1)
    continuous_invFun:=((lp.continuous.comp continuous_subtype_val).prodMk
      (ch.comp continuous_subtype_val)).subtype_mk back }
  have localD:IsLocalHomeomorph proj:=
    lp.comp (openQ.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp H.isOpenEmbedding.isLocalHomeomorph)
  exact ⟨proper,proper_local_homeomorph_isCoveringMap proper localD,
    proper_local_homeomorph_finite_fibers proper localD⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_normal_strip_finite_cover
