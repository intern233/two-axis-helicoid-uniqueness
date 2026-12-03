import TwoAxisHelicoid.PaperTwoControlledDiskSheets
import TwoAxisHelicoid.PaperTransverseNormalIncidence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- In a physical disk common windows for continuation of original material seeds and actual transversality everywhere near the compact disk give two ordered original normal graphs, with arbitrarily small height. -/
theorem two_original_normal_graphs_over_compact_disk {ι M:Type*} {l:Filter ι}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (Y:ι→M→E3) (N:M→E3)
    (cn:Continuous N) (inj:∀ i,Injective (Y i))
    (chart:∀ i p,
      let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y i ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y i ∘ e.symm) (e p)) ∧
        ∀ w,⟪fderiv ℝ (Y i ∘ e.symm) (e p) w,N p⟫=0)
    {Ω:Set ℂ} (op:IsOpen Ω) (X V:ℂ→E3) (sx:ContDiffOn ℝ ∞ X Ω) (sv:ContDiffOn ℝ ∞ V Ω)
    {r:ℝ} (rp:0<r) (sub:closedBall (0:ℂ) r⊆Ω)
    (seeds:∀ ε>0,∀ᶠ i in l,∃ p q:M,∃ b c:ℝ,b<c ∧ |b|<ε ∧ |c|<ε ∧
      Y i p=X 0+b • V 0 ∧ Y i q=X 0+c • V 0)
    (windows:∀ z∈Ω,∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ U⊆Ω ∧ ∀ K:Set ℂ, IsCompact K → K⊆U →
      ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ b∈K,∀ p:M,∀ t:ℝ,|t|<δ → Y i p=X b+t • V b →
        ∃ u:ℂ→ℝ,∃ f:ℂ→M,ContinuousOn u K ∧ ContinuousOn f K ∧ u b=t ∧ f b=p ∧
          ∀ w∈K,|u w|<ε ∧ Y i (f w)=X w+u w • V w)
    (angles:∀ z∈Ω,∃ U∈𝓝 z,∃ η:ℝ,0<η ∧ ∀ᶠ i in l,∀ w∈U,∀ p:M,∀ t:ℝ,|t|<η →
      Y i p=X w+t • V w → 1/2≤|⟪V w,N p⟫|) :
    ∀ ε>0,∀ᶠ i in l,∃ u v:ℂ→ℝ,∃ f g:ℂ→M,ContinuousOn u (ball 0 r) ∧
      ContinuousOn v (ball 0 r) ∧ ContinuousOn f (ball 0 r) ∧ ContinuousOn g (ball 0 r) ∧
      ∀ w∈ball (0:ℂ) r,u w<v w ∧ |u w|<ε ∧ |v w|<ε ∧
        Y i (f w)=X w+u w • V w ∧ Y i (g w)=X w+v w • V w := by
  classical
  let E:=fun i=>NormalSheetIncidence Ω X V (Y i) N
  let F:=fun (i:ι) (p:E i)=>p.1.1
  let h:=fun (i:ι) (p:E i)=>p.1.2.2
  let mark:=fun (i:ι) (p:E i)=>p.1.2.1
  have ch (i:ι):Continuous (h i):=continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have cm (i:ι):Continuous (mark i):=continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have localF (i:ι):IsLocalHomeomorph (F i):=normal_sheet_incidence_is_local_homeomorph op X V (Y i) N sx sv cn (chart i)
  have one (i:ι):Injective (fun p:E i=>(F i p,h i p)):=by
    intro p q eq
    have z:F i p=F i q:=congrArg (fun a:ℂ×ℝ=>a.1) eq
    have v:h i p=h i q:=congrArg (fun a:ℂ×ℝ=>a.2) eq
    have a:X (F i p)+h i p • V (F i p)=Y i (mark i p):=p.2.2.1
    have b:X (F i q)+h i q • V (F i q)=Y i (mark i q):=q.2.2.1
    rw [z,v] at a
    exact Subtype.ext (Prod.ext z (Prod.ext (inj i (a.symm.trans b)) v))
  have z0:(0:ℂ)∈Ω:=sub (mem_closedBall_self rp.le)
  have pair (δ:ℝ) (dp:0<δ):∀ᶠ i in l,∃ p q:E i,F i p=0 ∧ F i q=0 ∧ |h i p|<δ ∧ |h i q|<δ ∧ h i p<h i q:=by
    obtain ⟨U,Uz,η,ep,ac⟩:=angles 0 z0
    filter_upwards [seeds (min δ η) (lt_min dp ep),ac] with i pts angle
    obtain ⟨p,q,b,c,ord,bn,cn',pos1,pos2⟩:=pts
    have good {m:M} {t:ℝ} (ht:|t|<min δ η) (e:Y i m=X 0+t • V 0):(0,(m,t))∈E i:=by
      refine ⟨z0,e.symm,?_⟩
      have lower:=angle 0 (mem_of_mem_nhds Uz) m t (ht.trans_le (min_le_right _ _)) e
      intro zero
      rw [zero,abs_zero] at lower;norm_num at lower
    exact ⟨⟨(0,(p,b)),good bn pos1⟩,⟨(0,(q,c)),good cn' pos2⟩,rfl,rfl,bn.trans_le (min_le_left _ _),cn'.trans_le (min_le_left _ _),ord⟩
  have localData (z:ℂ) (hz:z∈closedBall 0 r):∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ ∀ ε>0,∃ δ:ℝ,0<δ ∧
      ∀ᶠ i in l,∀ p:E i,F i p∈U → |h i p|<δ → ∃ G:ℂ→E i,ContinuousOn G U ∧ G (F i p)=p ∧
        ∀ w∈U,F i (G w)=w ∧ |h i (G w)|<ε:=by
    obtain ⟨U,oU,uz,uΩ,win⟩:=windows z (sub hz)
    obtain ⟨T,nt,η,ηp,ang⟩:=angles z (sub hz)
    obtain ⟨R,Rp,Rsub⟩:=Metric.mem_nhds_iff.mp (inter_mem (oU.mem_nhds uz) nt)
    let C:=closedBall z (R/2)
    let W:=ball z (R/2)
    have WC:W⊆C:=ball_subset_closedBall
    have CU:C⊆U∩T:=(closedBall_subset_ball (half_lt_self Rp)).trans Rsub
    refine ⟨W,isOpen_ball,mem_ball_self (half_pos Rp),?_⟩
    intro ε ep
    obtain ⟨δ,dp,real⟩:=win C (isCompact_closedBall _ _) (fun w hw=>(CU hw).1) (min ε η) (lt_min ep ηp)
    refine ⟨δ,dp,?_⟩
    filter_upwards [real,ang] with i local' angle p winP small
    obtain ⟨u,f,cu,cf,u0,f0,bound⟩:=local' (F i p) (WC winP) (mark i p) (h i p) small p.2.2.1.symm
    have good (w:ℂ) (hw:w∈W):(w,(f w,u w))∈E i:=by
      obtain ⟨short,hit⟩:=bound w (WC hw)
      refine ⟨uΩ (CU (WC hw)).1,hit.symm,?_⟩
      have c:=angle w (CU (WC hw)).2 (f w) (u w) (short.trans_le (min_le_right _ _)) hit
      intro zero;rw [zero,abs_zero] at c;norm_num at c
    let G:=fun w=>if b:w∈W then (⟨(w,(f w,u w)),good w b⟩:E i) else p
    have gg (w:ℂ) (hw:w∈W):(G w).1=(w,(f w,u w)):=by simp [G,hw]
    have cg:ContinuousOn G W:=by
      apply (show Topology.IsInducing (Subtype.val:E i→ℂ×(M×ℝ)) from ⟨rfl⟩).continuousOn_iff.mpr
      exact (continuousOn_id.prodMk ((cf.mono WC).prodMk (cu.mono WC))).congr gg
    refine ⟨G,cg,Subtype.ext ((gg _ winP).trans (Prod.ext rfl (Prod.ext f0 u0))),?_⟩
    intro w hw
    have h1:F i (G w)=w:=congrArg Prod.fst (gg w hw)
    have h2:h i (G w)=u w:=congrArg (fun q:ℂ×(M×ℝ)=>q.2.2) (gg w hw)
    exact ⟨h1,h2 ▸ (bound w (WC hw)).1.trans_le (min_le_left _ _)⟩
  intro ε ep
  filter_upwards [two_small_sections_on_compactly_contained_disk F h localF ch one rp pair localData ε ep] with i sec
  obtain ⟨G,H,cG,cH,order⟩:=sec
  refine ⟨h i ∘ G,h i ∘ H,mark i ∘ G,mark i ∘ H,(ch i).comp_continuousOn cG,(ch i).comp_continuousOn cH,
    (cm i).comp_continuousOn cG,(cm i).comp_continuousOn cH,?_⟩
  intro w hw
  obtain ⟨fg,fh,gap,gsmall,hsmall⟩:=order w hw
  have eq (p:E i) (pw:F i p=w):Y i (mark i p)=X w+h i p • V w:=by
    have a:Y i (mark i p)=X (F i p)+h i p • V (F i p):=p.2.2.1.symm
    rwa [pw] at a
  exact ⟨gap,gsmall,hsmall,eq (G w) fg,eq (H w) fh⟩

end TwoAxisHelicoid.Paper
