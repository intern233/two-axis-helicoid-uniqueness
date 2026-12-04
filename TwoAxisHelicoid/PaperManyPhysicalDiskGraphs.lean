import TwoAxisHelicoid.PaperControlledPhysicalDiskGraphs
import TwoAxisHelicoid.PaperManyControlledDiskSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace
theorem many_original_normal_graphs_over_compact_disk {ι M:Type*} {l:Filter ι}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] (Y:ι→M→E3) (N:M→E3)
    (cn:Continuous N) (inj:∀ i,Injective (Y i))
    (chart:∀ i p,
      let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y i ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y i ∘ e.symm) (e p)) ∧
        ∀ w,⟪fderiv ℝ (Y i ∘ e.symm) (e p) w,N p⟫=0)
    {Ω:Set ℂ} (op:IsOpen Ω) (X V:ℂ→E3) (sx:ContDiffOn ℝ ∞ X Ω) (sv:ContDiffOn ℝ ∞ V Ω)
    {r:ℝ} (rp:0<r) (sub:closedBall (0:ℂ) r⊆Ω)
    (seeds:UnboundedHeightMultiplicity l (fun i b=>X 0+b • V 0∈range (Y i)))
    (windows:∀ z∈Ω,∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ U⊆Ω ∧ ∀ K:Set ℂ, IsCompact K → K⊆U →
      ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ b∈K,∀ p:M,∀ t:ℝ,|t|<δ → Y i p=X b+t • V b →
        ∃ u:ℂ→ℝ,∃ f:ℂ→M,ContinuousOn u K ∧ ContinuousOn f K ∧ u b=t ∧ f b=p ∧
          ∀ w∈K,|u w|<ε ∧ Y i (f w)=X w+u w • V w)
    (angles:∀ z∈Ω,∃ U∈𝓝 z,∃ η:ℝ,0<η ∧ ∀ᶠ i in l,∀ w∈U,∀ p:M,∀ t:ℝ,|t|<η →
      Y i p=X w+t • V w → 1/2≤|⟪V w,N p⟫|) :
    ∀ε>0,∀k:ℕ,∀ᶠ i in l,∃u:Fin k→ℂ→ℝ,∃f:Fin k→ℂ→M,
      (∀q,ContinuousOn (u q) (ball 0 r) ∧ ContinuousOn (f q) (ball 0 r)) ∧
      ∀w∈ball (0:ℂ) r,StrictMono (fun q=>u q w) ∧ ∀q,|u q w|<ε ∧ Y i (f q w)=X w+u q w • V w:=by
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
  have many:UnboundedHeightMultiplicity l (fun i t=>∃p:E i,F i p=0 ∧ h i p=t):=by
    intro δ dp k
    obtain ⟨U,Uz,η,ep,ac⟩:=angles 0 z0
    filter_upwards [seeds (min δ η) (lt_min dp ep) k,ac] with i pts angle
    obtain ⟨T,count,within⟩:=pts
    refine ⟨T,count,?_⟩
    intro t ht
    obtain ⟨small,p,hit⟩:=within t ht
    have good:(0,(p,t))∈E i:=by
      refine ⟨z0,hit.symm,?_⟩
      have lower:=angle 0 (mem_of_mem_nhds Uz) p t (small.trans_le (min_le_right _ _)) hit
      intro zero
      rw [zero,abs_zero] at lower;norm_num at lower
    exact ⟨small.trans_le (min_le_left _ _),⟨(0,p,t),good⟩,rfl,rfl⟩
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
  intro ε ep k
  filter_upwards [many_small_sections_on_compactly_contained_disk F h localF ch one rp many localData ε ep k] with i sections
  obtain ⟨G,cont,order⟩:=sections
  refine ⟨fun q=>h i ∘ G q,fun q=>mark i ∘ G q,fun q=>⟨(ch i).comp_continuousOn (cont q),(cm i).comp_continuousOn (cont q)⟩,?_⟩
  intro w hw
  refine ⟨(order w hw).1,?_⟩
  intro q
  obtain ⟨proj,small⟩:=(order w hw).2 q
  refine ⟨small,?_⟩
  have e:Y i (mark i (G q w))=X (F i (G q w))+h i (G q w) • V (F i (G q w)):=(G q w).2.2.1.symm
  rwa [proj] at e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.many_original_normal_graphs_over_compact_disk
