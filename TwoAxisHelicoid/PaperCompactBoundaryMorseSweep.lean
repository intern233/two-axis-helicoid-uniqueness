import TwoAxisHelicoid.PaperCompactBoundarySaddle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology TopologicalSpace Metric Function Bundle CategoryTheory CollarDeformation
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod Rplane 𝓘(ℝ)
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [Nonempty Y]

omit [T2Space Y] [Nonempty Y] in
theorem h1_definite_morse_disk_crossing {f:Y→ℝ} {h s r R:ℝ} (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    (disk:c.target=ball 0 R) (ss:s*s=1) (rp:0<r) (rr:r<R)
    (model : ∀w∈c.source,f w=h+s*(c w).re^2+s*(c w).im^2) :
    (c.source ∩ f ⁻¹' {h-s*r^2}=∅) ∧ ∃ u : SpinEmbeddedCircle Y,
      range u.curve.map=c.source ∩ f ⁻¹' {h+s*r^2} ∧ u.homology=0 := by
  have radial (w:Y) (ws:w∈c.source) : f w=h+s*‖c w‖^2 := by
    rw [model w ws,Complex.sq_norm,Complex.normSq_apply]
    ring
  have nz:s≠0 := by intro z;rw [z,zero_mul] at ss;exact zero_ne_one ss
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨ws,level⟩
    change f w=h-s*r^2 at level
    rw [radial w ws] at level
    have impossible : s*(‖c w‖^2+r^2)=0 := by linarith
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos rp))) ((mul_eq_zero.mp impossible).resolve_left nz)
  · have inside : sphere (0:ℂ) r⊆c.target := by
      rw [disk]
      exact sphere_subset_ball rr
    obtain ⟨u,inC,im⟩ := spin_embedded_coordinate_circle c rp inside
    refine ⟨u,?_,h1_embedded_curve_in_coordinate_disk_zero c (rp.trans rr) disk u (fun q=>(inC q).1)⟩
    rw [im]
    ext w
    constructor
    · rintro ⟨ws,sph⟩
      have n : ‖c w‖=r := by simpa only [mem_preimage,mem_sphere,dist_zero_right] using sph
      exact ⟨ws,by change f w=h+s*r^2;rw [radial w ws,n]⟩
    · rintro ⟨ws,fy⟩
      change f w=h+s*r^2 at fy
      rw [radial w ws,add_right_inj] at fy
      have es := mul_left_cancel₀ nz fy
      have n : ‖c w‖=r := by nlinarith [norm_nonneg (c w)]
      exact ⟨ws,by simpa only [mem_preimage,mem_sphere,dist_zero_right] using n⟩
theorem h1_definite_critical_slab_preserves_total {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    {h s r R:ℝ} (c:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y ℂ ∞)
    (disk:c.target=ball 0 R) (ss:s*s=1) (rp:0<r) (rr:r<R)
    (model : ∀w∈c.source,f w=h+s*(c w).re^2+s*(c w).im^2)
    (ck:IsCompact (f ⁻¹' Icc (h-r^2) (h+r^2)))
    (reg:∀y,f y∈Icc (h-r^2) (h+r^2)→y∉c.source→spinSurfaceRegularAt f y) (z:geometricSingularH1 Y) :
    h1RealizedOn (f ⁻¹' {h-s*r^2}) z ↔ h1RealizedOn (f ⁻¹' {h+s*r^2}) z := by
  let K:=f ⁻¹' Icc (h-r^2) (h+r^2) \ c.source
  let L:=c.symm '' closedBall (0:ℂ) r
  obtain ⟨kc,lc,sep,split⟩:=spin_definite_slab_separation c disk ss rp rr model ck
  have includeL:L⊆c.source := by
    rintro _ ⟨v,vb,rfl⟩
    exact c.map_target (disk ▸ closedBall_subset_ball rr vb)
  obtain ⟨empty,cap,capImage,capZero⟩:=h1_definite_morse_disk_crossing c disk ss rp rr model
  have endpoints:h-s*r^2∈Icc (h-r^2) (h+r^2) ∧ h+s*r^2∈Icc (h-r^2) (h+r^2) := by
    have sign:(s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp sign with e|e
    · have eq:s=1 := by linarith
      subst s;constructor <;> constructor <;> nlinarith [sq_nonneg r]
    · have eq:s= -1 := by linarith
      subst s;constructor <;> constructor <;> nlinarith [sq_nonneg r]
  have first : K ∩ f ⁻¹' {h-s*r^2}=f ⁻¹' {h-s*r^2} := by
    apply inter_eq_right.mpr
    intro y lev
    change f y=h-s*r^2 at lev
    refine ⟨show f y∈Icc (h-r^2) (h+r^2) by rw [lev];exact endpoints.1,fun ys=>?_⟩
    exact (notMem_empty y) (empty ▸ (show y∈c.source ∩ f ⁻¹' {h-s*r^2} from ⟨ys,lev⟩))
  have travel {r₀ r₁:ℝ} (h₀:r₀∈Icc (h-r^2) (h+r^2)) (h₁:r₁∈Icc (h-r^2) (h+r^2))
      (input:h1RealizedOn (K ∩ f ⁻¹' {r₀}) z) : h1RealizedOn (K ∩ f ⁻¹' {r₁}) z := by
    obtain ⟨J,inst,u,au,cu,su⟩ := input
    obtain ⟨v,av,cv,sv⟩:=h1_separated_regular_slab_preserves_spin sf kc lc.isClosed sep split (fun y m=>reg y m.1 m.2) h₀ h₁ u au cu
    exact ⟨J,inst,v,av,cv,(Finset.sum_congr rfl (fun j _=>sv j)).trans su⟩
  constructor
  · intro hz
    have regular:=travel endpoints.1 endpoints.2 (first.symm ▸ hz)
    have localSpin:=h1_realized_single cap
    have dis:Disjoint (K∩f ⁻¹' {h+s*r^2}) (range cap.curve.map) := by
      rw [capImage];exact disjoint_left.mpr (fun _ a b=>a.1.2 b.1)
    have eqAll:(K∩f ⁻¹' {h+s*r^2}) ∪ range cap.curve.map=f ⁻¹' {h+s*r^2} := by
      rw [capImage]
      ext y
      constructor
      · exact fun h=>h.elim And.right And.right
      · intro lev
        by_cases yS:y∈c.source
        · exact Or.inr ⟨yS,lev⟩
        · exact Or.inl ⟨⟨show f y∈Icc (h-r^2) (h+r^2) by change f y=h+s*r^2 at lev;rw [lev];exact endpoints.2,yS⟩,lev⟩
    simpa only [eqAll,capZero,add_zero] using h1_realized_disjoint_union dis regular localSpin
  · intro hz
    have inside:f ⁻¹' {h+s*r^2} ⊆ K ∪ L := by
      intro y m;apply split;change f y=h+s*r^2 at m;change f y∈Icc (h-r^2) (h+r^2);rw [m];exact endpoints.2
    have cut:=h1_realized_restrict_zero_region kc.isClosed lc.isClosed sep inside (fun u hit=>
      h1_embedded_curve_in_coordinate_disk_zero c (rp.trans rr) disk u (fun q=>includeL (hit (mem_range_self q)))) hz
    exact first ▸ travel endpoints.2 endpoints.1 cut
theorem h1_single_morse_critical_height_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {p:Y} (critical:¬spinSurfaceRegularAt f p) (morse:spinSurfaceMorseAt f p)
    {η:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (f p-η) (f p+η)))
    (regular:∀y,f y∈Icc (f p-η) (f p+η)→y≠p→spinSurfaceRegularAt f y):
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:geometricSingularH1 Y,
      h1RealizedOn (f ⁻¹' {f p-e}) z ↔ h1RealizedOn (f ⁻¹' {f p+e}) z :=by
  obtain ⟨s,t,R,c,ss,tt,rp,pc,cen,disk,model⟩:=spin_critical_actual_coordinate_disk sf morse critical
  have same:s=t ∨ t= -s:=by
    have z:(s-t)*(s+t)=0:=by nlinarith
    rcases mul_eq_zero.mp z with z|z
    · left;linarith
    · right;linarith
  rcases same with rfl|es
  · refine ⟨min η (R^2),lt_min positive (sq_pos_of_pos rp),?_⟩
    intro e he z
    obtain ⟨range,small⟩:=lt_min_iff.mp he.2
    let r:=Real.sqrt e
    have rr:r^2=e:=Real.sq_sqrt he.1.le
    have pos:0<r:=Real.sqrt_pos.mpr he.1
    have rR:r<R:=by nlinarith
    have sub:Icc (f p-r^2) (f p+r^2)⊆Icc (f p-η) (f p+η):=by
      rintro q ⟨h₁,h₂⟩;constructor <;> linarith
    have ck:IsCompact (f ⁻¹' Icc (f p-r^2) (f p+r^2)):=compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) (preimage_mono sub)
    have key:=h1_definite_critical_slab_preserves_total sf c disk ss pos rR model ck
      (fun y hy ys=>regular y (sub hy) (fun eq=>ys (eq ▸ pc))) z
    rw [rr] at key
    have zz:(s-1)*(s+1)=0:=by nlinarith
    rcases mul_eq_zero.mp zz with z₁|z₁
    · rw [show s=1 by linarith,one_mul] at key;exact key
    · rw [show s= -1 by linarith,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg] at key;exact key.symm
  · apply h1_saddle_critical_slab_preserves_total sf positive compact c pc cen rp disk ss _ regular
    intro y ys
    rw [model y ys,es];ring
theorem h1_realized_regular_slab_iff {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {a b:ℝ} (ab:a≤b)
    (compact:IsCompact (f ⁻¹' Icc a b)) (regular:∀y,f y∈Icc a b→spinSurfaceRegularAt f y) (z:geometricSingularH1 Y):
    h1RealizedOn (f ⁻¹' {a}) z ↔ h1RealizedOn (f ⁻¹' {b}) z :=by
  have move {x y:ℝ} (xh:x∈Icc a b) (yh:y∈Icc a b) (m:h1RealizedOn (f ⁻¹' {x}) z):
      h1RealizedOn (f ⁻¹' {y}) z :=by
    obtain ⟨J,fj,u,apart,cover,v⟩:=m
    obtain ⟨w,aw,cw,vw⟩:=h1_compact_regular_slab_preserves_spin sf compact regular xh yh u apart cover
    refine ⟨J,fj,w,aw,cw,?_⟩
    rw [←v];exact Finset.sum_congr rfl (fun j _=>vw j)
  exact ⟨move (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab),move (right_mem_Icc.mpr ab) (left_mem_Icc.mpr ab)⟩

theorem h1_compact_simple_morse_sweep {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f) {a b:ℝ} (ab:a≤b)
    (compact:IsCompact (f ⁻¹' Icc a b)) (morse:∀y,f y∈Icc a b→spinSurfaceMorseAt f y)
    (critical:(f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}).Finite)
    (distinct:InjOn f (f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}))
    (ra:∀y,f y=a→spinSurfaceRegularAt f y) (rb:∀y,f y=b→spinSurfaceRegularAt f y) (z:geometricSingularH1 Y):
    h1RealizedOn (f ⁻¹' {a}) z ↔ h1RealizedOn (f ⁻¹' {b}) z :=by
  classical
  let C:= f ⁻¹' Icc a b ∩ {y | ¬spinSurfaceRegularAt f y}
  let D:Finset ℝ:=(critical.image f).toFinset
  have crit (h:ℝ):h∈D ↔ ∃y∈C,f y=h:=by exact (critical.image f).mem_toFinset
  have ca:a∉D:=by rintro ha;obtain ⟨y,hy,h⟩:=(crit _).mp ha;exact hy.2 (ra y h)
  have cb:b∉D:=by rintro hb;obtain ⟨y,hy,h⟩:=(crit _).mp hb;exact hy.2 (rb y h)
  have compactBand {l r:ℝ} (sub:Icc l r⊆Icc a b):IsCompact (f ⁻¹' Icc l r):=
    compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) (preimage_mono sub)
  apply spin_propagate_across_finite_heights (fun h=>h1RealizedOn (f ⁻¹' {h}) z) D ab ca cb
  · intro l r hl hr lr avoid
    have sub:Icc l r⊆Icc a b:=Icc_subset_Icc hl.1 hr.2
    apply h1_realized_regular_slab_iff sf lr (compactBand sub) _ z
    intro y hy
    by_contra notreg
    exact avoid (f y) ((crit _).mpr ⟨y,⟨sub hy,notreg⟩,rfl⟩) hy
  · intro h hd hr
    obtain ⟨p,pc,fp⟩:=(crit h).mp hd
    obtain ⟨r,rp,isol⟩:=spin_isolate_finite_height D h
    let η:=min r (min (h-a) (b-h))
    have pos:0<η:=lt_min rp (lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2))
    have bound:η≤r ∧ η≤h-a ∧ η≤b-h:=⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩
    have sub:Icc (f p-η) (f p+η)⊆Icc a b:=by rw [fp];rintro t ⟨ht,ht'⟩;constructor <;> linarith [bound.2.1,bound.2.2]
    have reg (y:Y) (hy:f y∈Icc (f p-η) (f p+η)) (ne:y≠p):spinSurfaceRegularAt f y:=by
      by_contra bad
      have yc:y∈C:=⟨sub hy,bad⟩
      have yR:f y∈Icc (h-r) (h+r):=⟨by linarith [hy.1,bound.1],by linarith [hy.2,bound.1]⟩
      have same:=isol (f y) ((crit _).mpr ⟨y,yc,rfl⟩) yR
      exact ne (distinct yc pc (same.trans fp.symm))
    obtain ⟨δ,dp,maintain⟩:=h1_single_morse_critical_height_preserves_total sf pc.2 (morse p pc.1) pos (compactBand sub) reg
    rw [fp] at maintain
    exact ⟨δ,dp,fun e he=>maintain e he z⟩

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] 

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_empty_has_total_zero : h1RealizedOn (∅:Set Y) 0 :=by
  let u (j:Empty):SpinEmbeddedCircle Y:=j.elim
  refine ⟨Empty,inferInstance,u,fun j=>j.elim,?_,?_⟩
  · simp
  · simp [spinEmbeddedTotalH1]


end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [ConnectedSpace Y]

theorem h1_zero_level_of_compact_simple_morse_sublevel {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (compact:IsCompact (f ⁻¹' Iic 0)) (morse:∀x,f x≤0→spinSurfaceMorseAt f x)
    (fin:(f ⁻¹' Iic 0∩{x|¬spinSurfaceRegularAt f x}).Finite) (sep:InjOn f (f ⁻¹' Iic 0∩{x|¬spinSurfaceRegularAt f x}))
    (reg:∀y,f y=0→spinSurfaceRegularAt f y):h1RealizedOn (f ⁻¹' {0}) 0 :=by
  obtain ⟨b,lb⟩:=(compact.image sf.continuous).bddBelow
  let a:=min 0 b-1
  have neg:a<0:=by dsimp [a];linarith [min_le_left (0:ℝ) b]
  have low:a<b:=by dsimp [a];linarith [min_le_right (0:ℝ) b]
  have none (y:Y):f y≠a:=by
    intro eq
    have val:b≤f y:=lb ⟨y,show f y≤0 from eq ▸ neg.le,rfl⟩
    linarith
  have zerof:f ⁻¹' {a}=∅:=by ext y;simp [none y]
  have sub:f ⁻¹' Icc a 0⊆f ⁻¹' Iic 0:=fun _ h=>h.2
  have regSub:(f ⁻¹' Icc a 0 ∩ {y | ¬spinSurfaceRegularAt f y})⊆(f ⁻¹' Iic 0 ∩ {y | ¬spinSurfaceRegularAt f y}):=inter_subset_inter_left _ sub
  have ck:=compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) sub
  have eq:=h1_compact_simple_morse_sweep sf neg.le ck (fun y hy=>morse y hy.2) (fin.subset regSub) (sep.mono regSub)
    (fun y ya=>(none y ya).elim) reg 0
  rw [zerof] at eq
  exact eq.mp (h1_empty_has_total_zero)

theorem h1_boundary_of_compact_regular_sublevel {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    (ck:IsCompact (f ⁻¹' Iic 0)) (reg:∀y,f y=0→spinSurfaceRegularAt f y):
    h1RealizedOn (f ⁻¹' {0}) 0:=by
  by_cases non:∃y,f y=0
  · let K:=f ⁻¹' Iic 0
    obtain ⟨g,sg,germ,zg,pos,_,mg⟩:=spin_morse_preserving_regular_zero ck f sf reg
    have transfer {h k:Y→ℝ} {y:Y} (loc:h =ᶠ[𝓝 y] k) (rk:spinSurfaceRegularAt k y):spinSurfaceRegularAt h y:=by
      obtain ⟨a,ay,nz⟩:=rk
      let c:=chartAt ℂ a
      have sb:Tendsto c.symm (𝓝 (c y)) (𝓝 y):=by simpa only [c.left_inv ay] using (c.symm.continuousAt (c.map_source ay)).tendsto
      refine ⟨a,ay,?_⟩
      change fderiv ℝ (h ∘ c.symm) (c y)≠0
      rw [(loc.comp_tendsto sb).fderiv_eq (𝕜:=ℝ)]
      exact nz
    have rg (y:Y) (hy:g y=0):spinSurfaceRegularAt g y:=transfer (germ y ((zg y).mp hy)) (reg y ((zg y).mp hy))
    obtain ⟨h,sh,hg,zh,_,mh,sep⟩:=spin_morse_distinct_critical_heights ck g sg mg rg
    have posh:=spin_sign_agrees_of_same_regular_germ sg.continuous sh.continuous zh hg (non.imp (fun y hy=>(zg y).mpr hy))
    have eqK : h ⁻¹' Iic 0=K:=by
      ext y
      change h y≤0 ↔ f y≤0
      simpa only [not_lt] using ((posh y).trans (pos y)).not
    have sweep:=h1_zero_level_of_compact_simple_morse_sublevel sh (eqK ▸ ck)
      (fun y hy=>mh y (show y∈K by rw [←eqK]; exact hy)) (eqK ▸ spin_morse_critical_points_finite sh ck mh)
      (eqK ▸ sep) (fun y hy=>transfer (hg y ((zh y).mp hy)) (rg y ((zh y).mp hy)))
    have ez:h ⁻¹' {0}=f ⁻¹' {0}:=Set.ext (fun y=>(zh y).trans (zg y))
    exact ez ▸ sweep
  · have ez:f ⁻¹' {0}=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun y hy=>non ⟨y,hy⟩)
    rw [ez]
    exact h1_empty_has_total_zero

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.h1_definite_morse_disk_crossing
#print axioms TwoAxisHelicoid.Paper.h1_definite_critical_slab_preserves_total
#print axioms TwoAxisHelicoid.Paper.h1_single_morse_critical_height_preserves_total
#print axioms TwoAxisHelicoid.Paper.h1_realized_regular_slab_iff
#print axioms TwoAxisHelicoid.Paper.h1_compact_simple_morse_sweep
#print axioms TwoAxisHelicoid.Paper.h1_empty_has_total_zero
#print axioms TwoAxisHelicoid.Paper.h1_zero_level_of_compact_simple_morse_sublevel
#print axioms TwoAxisHelicoid.Paper.h1_boundary_of_compact_regular_sublevel
