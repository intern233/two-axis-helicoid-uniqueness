import TwoAxisHelicoid.PaperMatchedRadialSections
import TwoAxisHelicoid.PaperCompactSeedWindows

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology ContDiff Manifold

theorem controlled_matched_disk_section_of_radial_lifts {E:Type*} [TopologicalSpace E] [T2Space E]
    {F:E→ℂ} (localF:IsLocalHomeomorph F) {r:ℝ} (rp:0<r) {p:E} (origin:F p=0) (allowed:Set E)
    (lifts:∀ z∈ball (0:ℂ) r,∃ γ:ℝ→E,ContinuousOn γ (Icc 0 1) ∧ γ 0=p ∧
      ∀ t∈Icc (0:ℝ) 1,F (γ t)=t • z ∧ γ t∈allowed) :
    ∃ G:ℂ→E,ContinuousOn G (ball (0:ℂ) r) ∧ G 0=p ∧ ∀ z∈ball (0:ℂ) r,F (G z)=z ∧ G z∈allowed := by
  classical
  let U:=ball (0:ℂ) r
  have h (z:U) := lifts z z.property
  choose η cont start proj using h
  let β:=fun z:ℂ×ℝ=>if h:z.1∈U then η ⟨z.1,h⟩ z.2 else p
  have cp (z:ℂ) (hz:z∈U):ContinuousOn (fun t=>β (z,t)) (Icc 0 1):=by simpa [β,hz] using cont ⟨z,hz⟩
  have initial (z:ℂ) (hz:z∈U):β (z,0)=p:=by simpa [β,hz] using start ⟨z,hz⟩
  have base (z:ℂ) (hz:z∈U) (t:ℝ) (ht:t∈Icc 0 1):F (β (z,t))=t • z:=by simpa [β,hz] using (proj ⟨z,hz⟩ t ht).1
  have family:ContinuousOn β (U ×ˢ Icc 0 1):=DifferentialGeometry.continuousOn_lift_family
    localF isOpen_ball (G:=fun q:ℂ×ℝ=>q.2 • q.1) (continuous_snd.smul continuous_fst).continuousOn cp initial base
  let G:=fun z:ℂ=>β (z,1)
  have zU:(0:ℂ)∈U:=mem_ball_self rp
  have zI:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have oI:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have same:= (T2Space.isSeparatedMap F).eqOn_of_comp_eqOn localF.isLocallyInjective isPreconnected_Icc
    (cp 0 zU) (continuousOn_const (c:=p))
    (fun t ht=>show F (β (0,t))=F p from (base 0 zU t ht).trans (by rw [smul_zero,origin])) zI (initial 0 zU)
  exact ⟨G,family.comp (continuousOn_id.prodMk continuousOn_const) (fun z hz=>⟨hz,oI⟩),
    same oI,fun z hz=>⟨(base z hz 1 oI).trans (one_smul ℝ z),by
      have zIn:z∈U:=hz
      simpa [G,β,zIn] using (proj ⟨z,zIn⟩ 1 oI).2⟩⟩

theorem controlled_radially_lifted_sheets_keep_order {E:Type*} [TopologicalSpace E] [T2Space E]
    {F:E→ℂ} (localF:IsLocalHomeomorph F) (height:E→ℝ) (ch:Continuous height)
    (inj:Function.Injective (fun p:E=>(F p,height p))) {r:ℝ} (rp:0<r) {p q:E}
    (p₀:F p=0) (q₀:F q=0) (order:height p<height q) (allowed:Set E)
    (lifts:∀ e∈({p,q}:Set E),∀ z∈ball (0:ℂ) r,∃ γ:ℝ→E,ContinuousOn γ (Icc 0 1) ∧ γ 0=e ∧
      ∀ t∈Icc (0:ℝ) 1,F (γ t)=t • z ∧ γ t∈allowed) :
    ∃ G H:ℂ→E,ContinuousOn G (ball (0:ℂ) r) ∧ ContinuousOn H (ball (0:ℂ) r) ∧
      G 0=p ∧ H 0=q ∧ ∀ z∈ball (0:ℂ) r,F (G z)=z ∧ F (H z)=z ∧ height (G z)<height (H z) ∧ G z∈allowed ∧ H z∈allowed := by
  obtain ⟨G,cG,baseG,gG⟩:=controlled_matched_disk_section_of_radial_lifts localF rp p₀ allowed (lifts p (by simp))
  obtain ⟨H,cH,baseH,gH⟩:=controlled_matched_disk_section_of_radial_lifts localF rp q₀ allowed (lifts q (by simp))
  have conn: IsPreconnected (ball (0:ℂ) r):=(convex_ball (0:ℂ) r).isPreconnected
  have origin: (0:ℂ)∈ball (0:ℂ) r:=mem_ball_self rp
  have neq (z:ℂ) (hz:z∈ball (0:ℂ) r):height (H z)-height (G z)≠0:=by
    intro same
    have meet: H z=G z:=inj (Prod.ext ((gH z hz).1.trans (gG z hz).1.symm) (sub_eq_zero.mp same))
    have eq:= (T2Space.isSeparatedMap F).eqOn_of_comp_eqOn localF.isLocallyInjective conn cH cG
      (fun x hx=>(gH x hx).1.trans (gG x hx).1.symm) hz meet origin
    rw [baseH,baseG] at eq
    exact order.ne (congrArg height eq).symm
  have gt:0<height (H 0)-height (G 0):=by rw [baseH,baseG];exact sub_pos.mpr order
  refine ⟨G,H,cG,cH,baseG,baseH,fun z hz=>⟨(gG z hz).1,(gH z hz).1,sub_pos.mp ?_,(gG z hz).2,(gH z hz).2⟩⟩
  exact conn.lt_of_ne ((ch.comp_continuousOn cH).sub (ch.comp_continuousOn cG)) neq ⟨0,origin,gt⟩ hz

/-- For fundamental parameter disks, arbitrarily close ordered seeds on the central physical line and local geometric windows around every parameter produce two globally ordered genuine sheets uniformly inside any specified height bound. -/
theorem two_small_sections_on_compactly_contained_disk {ι:Type*} {l:Filter ι}
    {E:ι→Type*} [∀ i,TopologicalSpace (E i)] [∀ i,T2Space (E i)] (F:∀ i,E i→ℂ) (h:∀ i,E i→ℝ)
    (localF:∀ i,IsLocalHomeomorph (F i)) (ch:∀ i,Continuous (h i))
    (inj:∀ i,Injective (fun p:E i=>(F i p,h i p))) {r:ℝ} (rp:0<r)
    (seeds:∀ δ>0,∀ᶠ i in l,∃ p q:E i,F i p=0 ∧ F i q=0 ∧ |h i p|<δ ∧ |h i q|<δ ∧ h i p<h i q)
    (near:∀ z∈closedBall (0:ℂ) r,∃ U:Set ℂ,IsOpen U ∧ z∈U ∧ ∀ ε>0,∃ δ:ℝ,0<δ ∧
      ∀ᶠ i in l,∀ p:E i,F i p∈U → |h i p|<δ → ∃ G:ℂ→E i,
      ContinuousOn G U ∧ G (F i p)=p ∧ ∀ z∈U,F i (G z)=z ∧ |h i (G z)|<ε) :
    ∀ ε>0,∀ᶠ i in l,∃ G H:ℂ→E i,ContinuousOn G (ball 0 r) ∧ ContinuousOn H (ball 0 r) ∧
      ∀ z∈ball (0:ℂ) r,F i (G z)=z ∧ F i (H z)=z ∧ h i (G z)<h i (H z) ∧
        |h i (G z)|<ε ∧ |h i (H z)|<ε := by
  let err:=fun (i:ι) (p:E i)=>|h i p|
  obtain ⟨w,wp,uniform⟩:=compact_uniform_sheet_windows F err (isCompact_closedBall _ _) near
  have windows (ε:ℝ) (ep:0<ε):∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ p:E i,F i p∈ball 0 r → err i p<δ →
      ∃ G:ℂ→E i,ContinuousOn G (ball (F i p) w) ∧ G (F i p)=p ∧ ∀ z∈ball (F i p) w,F i (G z)=z ∧ err i (G z)<ε := by
    obtain ⟨δ,dp,ev⟩:=uniform ε ep
    exact ⟨δ,dp,ev.mono (fun _ e p hz=>e p (ball_subset_closedBall hz))⟩
  intro ε ep
  obtain ⟨δ,dp,paths⟩:=radial_sheet_paths_of_uniform_windows F err rp wp windows ε ep
  filter_upwards [seeds δ dp,paths] with i centers path
  obtain ⟨p,q,p0,q0,ps,qs,ord⟩:=centers
  let allowed: Set (E i):={j|err i j<ε}
  obtain ⟨G,H,cG,cH,_,_,data⟩:=controlled_radially_lifted_sheets_keep_order (localF i) (h i) (ch i) (inj i) rp p0 q0 ord allowed (by
    intro e he z hz
    rcases mem_insert_iff.mp he with h|h
    · subst e;exact path p p0 ps z hz
    · have heq:e=q:=mem_singleton_iff.mp h
      rw [heq]
      exact path q q0 qs z hz)
  exact ⟨G,H,cG,cH,data⟩

end TwoAxisHelicoid.Paper
