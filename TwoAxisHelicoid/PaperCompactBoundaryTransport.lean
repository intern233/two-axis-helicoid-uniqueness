import TwoAxisHelicoid.PaperCompactBoundaryClasses

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology TopologicalSpace Metric Function Bundle CategoryTheory CollarDeformation
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod Rplane 𝓘(ℝ)
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] 

theorem h1_realized_slice_transport (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞)
    {A B:Set Y} {s:ℝ} (fix:∀p∈T.source,(T p).2=p.2)
    (zero:∀x∈A,T (x,0)=(x,0)) (src:∀x∈A,∀t,|t|≤|s|→(x,t)∈T.source)
    (tar:∀y∈B,(y,s)∈T.target)
    (corresp:∀x,(x,s)∈T.source→(x∈A ↔ (T (x,s)).1∈B))
    {z:geometricSingularH1 Y} (az:h1RealizedOn A z) : h1RealizedOn B z := by
  obtain ⟨J,inst,u,apart,cover,sv⟩:=az
  have inA (j:J) (q:OrientationCircle):(u j).curve.map q∈A := cover ▸ mem_iUnion.mpr ⟨j,mem_range_self q⟩
  have band (j:J) (q:OrientationCircle) (t:ℝ) (ht:|t|≤|s|):((u j).curve.map q,t)∈T.source := src _ (inA j q) t ht
  let v (j:J):=spinTransportedEmbeddedCircle T fix (u j) s (fun q=>band j q s le_rfl)
  have equal (j:J) (q:OrientationCircle):T ((u j).curve.map q,s)=((v j).curve.map q,s) := Prod.ext rfl (fix _ (band j q s le_rfl))
  refine ⟨J,inst,v,?_,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨t,eq⟩
    have im:T ((u j).curve.map t,s)=T ((u i).curve.map q,s) := by rw [equal,equal,eq]
    have pre:=T.toOpenPartialHomeomorph.injOn (band j t s le_rfl) (band i q s le_rfl) im
    exact disjoint_left.mp (apart ne) (mem_range_self q) ⟨t,congrArg Prod.fst pre⟩
  · ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,q,rfl⟩
      exact (corresp _ (band j q s le_rfl)).mp (inA j q)
    · intro yB
      have yt:=tar y yB
      let p:=T.symm (y,s)
      have ps:p∈T.source := T.map_target yt
      have eq:T p=(y,s) := T.right_inv yt
      have time:s=p.2 := (congrArg Prod.snd eq).symm.trans (fix _ ps)
      have back:(p.1,s)=p := Prod.ext rfl time
      have mp:=corresp p.1 (back.symm ▸ ps)
      rw [back,eq] at mp
      obtain ⟨j,q,hit⟩:=mem_iUnion.mp (cover.symm ▸ mp.mpr yB)
      have same:((u j).curve.map q,s)=p := Prod.ext hit time
      exact mem_iUnion.mpr ⟨j,q,congrArg Prod.fst ((equal j q).symm.trans ((congrArg T same).trans eq))⟩
  · refine (Finset.sum_congr rfl (fun j _=>?_)).trans sv
    exact h1_value_invariant_under_height_translation T fix (u j) s (fun q=>zero _ (inA j q)) (band j)

theorem h1_realized_slice_equivalence (T:PartialDiffeomorph PI PI (Y×ℝ) (Y×ℝ) ∞)
    {A B Q:Set Y} {s:ℝ} (aQ:A⊆Q) (bQ:B⊆Q)
    (fix:∀p∈T.source,(T p).2=p.2) (zero:∀x∈Q,T (x,0)=(x,0))
    (tube:∀x∈Q,∀t,|t|≤|s|→(x,t)∈T.source ∩ T.target)
    (corresp:∀x,(x,s)∈T.source→(x∈A ↔ (T (x,s)).1∈B))
    (z:geometricSingularH1 Y) : h1RealizedOn A z ↔ h1RealizedOn B z := by
  have inv (p:Y×ℝ) (pt:p∈T.target):(T.symm p).2=p.2 := (fix _ (T.map_target pt)).symm.trans (congrArg Prod.snd (T.right_inv pt))
  constructor
  · exact h1_realized_slice_transport T fix (fun x xa=>zero x (aQ xa)) (fun x xa t ht=>(tube x (aQ xa) t ht).1)
      (fun y yb=>(tube y (bQ yb) s le_rfl).2) corresp
  · apply h1_realized_slice_transport T.symm inv
    · intro y yb
      have source := (tube y (bQ yb) 0 (by simp)).1
      exact (congrArg T.invFun (zero y (bQ yb)).symm).trans (T.left_inv source)
    · exact fun y yb t ht=>(tube y (bQ yb) t ht).2
    · exact fun x xa=>(tube x (aQ xa) s le_rfl).1
    · intro y yt
      let p:=T.symm (y,s)
      have ps:p∈T.source := T.map_target yt
      have eq:(p.1,s)=p := Prod.ext rfl (inv (y,s) yt).symm
      have m:=corresp p.1 (eq.symm ▸ ps)
      have out:T p=(y,s) := T.right_inv yt
      rw [eq,out] at m
      exact m.symm

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [Nonempty Y]

theorem h1_compact_regular_slab_single_step {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {a b:ℝ} (ck : IsCompact (f ⁻¹' Icc a b)) (reg : ∀y,f y∈Icc a b→spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀ (r s:ℝ),r∈Icc a b → r+s∈Icc a b → |s|<δ →
      ∀ (J : Type) [Fintype J] (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u →
      (⋃ j,range (u j).curve.map)=f ⁻¹' {r} → ∃ v:J→SpinEmbeddedCircle Y,
      spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=f ⁻¹' {r+s} ∧
        ∀ j,(v j).homology=(u j).homology := by
  obtain ⟨T,δ,dp,tube,zero,moves⟩ := spin_compact_regular_height_translation sf ck reg
  have fix := fun p hp=>(moves p hp).1
  refine ⟨δ,dp,?_⟩
  intro r s hr hs small J inst u apart cover
  have level (j:J) (q:OrientationCircle) : f ((u j).curve.map q)=r := by
    have m : (u j).curve.map q∈⋃ k,range (u k).curve.map := mem_iUnion.mpr ⟨j,mem_range_self q⟩
    rwa [cover] at m
  have time {t:ℝ} (h : |t|≤|s|) : t∈Ioo (-δ) δ := abs_lt.mp (h.trans_lt small)
  have band (j:J) (q:OrientationCircle) (t:ℝ) (ht:|t|≤|s|) : ((u j).curve.map q,t)∈T.source :=
    (tube (a:=((u j).curve.map q,t)) ⟨show f ((u j).curve.map q)∈Icc a b by rw [level];exact hr,time ht⟩).1
  let v (j:J) := spinTransportedEmbeddedCircle T fix (u j) s (fun q=>band j q s le_rfl)
  have spin (j:J) : (v j).homology=(u j).homology :=
    h1_value_invariant_under_height_translation T fix (u j) s (fun q=>zero _ (by change f ((u j).curve.map q)∈Icc a b;rw [level];exact hr)) (band j)
  have output (j:J) (q:OrientationCircle) : T ((u j).curve.map q,s)=((v j).curve.map q,s) :=
    Prod.ext rfl (fix _ (band j q s le_rfl))
  refine ⟨v,?_,?_,spin⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨t,eq⟩
    have im : T ((u j).curve.map t,s)=T ((u i).curve.map q,s) := by rw [output,output,eq]
    have pre := T.toOpenPartialHomeomorph.injOn (band j t s le_rfl) (band i q s le_rfl) im
    exact Set.disjoint_left.mp (apart ne) (mem_range_self q) ⟨t,congrArg Prod.fst pre⟩
  · ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,q,rfl⟩
      have h := (moves _ (band j q s le_rfl)).2
      rw [output,level] at h
      exact h
    · intro ylev
      change f y=r+s at ylev
      have ty : (y,s)∈T.target := (tube (a:=(y,s)) ⟨show f y∈Icc a b by rw [ylev];exact hs,time le_rfl⟩).2
      let p := T.symm (y,s)
      have ps : p∈T.source := T.map_target ty
      have eq : T p=(y,s) := T.right_inv ty
      obtain ⟨p2,pf⟩ := moves p ps
      rw [eq] at p2 pf
      change s=p.2 at p2
      change f y=f p.1+p.2 at pf
      have pl : f p.1=r := by linarith
      obtain ⟨j,q,hit⟩ := mem_iUnion.mp (show p.1∈⋃ j,range (u j).curve.map by rw [cover];exact pl)
      have same : ((u j).curve.map q,s)=p := Prod.ext hit p2
      exact mem_iUnion.mpr ⟨j,q,(congrArg Prod.fst ((output j q).symm.trans ((congrArg T same).trans eq)))⟩
theorem h1_separated_regular_slab_single_step {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
     {K L:Set Y} {a b:ℝ} (ck:IsCompact K) (cl:IsClosed L) (sep:Disjoint K L)
    (slab:f ⁻¹' Icc a b⊆K ∪ L) (reg:∀y∈K,spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀ (r s:ℝ),r∈Icc a b → r+s∈Icc a b → |s|<δ →
      ∀ (J : Type) [Fintype J] (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u →
      (⋃ j,range (u j).curve.map)=K ∩ f ⁻¹' {r} → ∃ v:J→SpinEmbeddedCircle Y,
      spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {r+s} ∧
        ∀ j,(v j).homology=(u j).homology := by
  obtain ⟨T,δ,dp,tube,zero,moves⟩ := spin_separated_compact_height_translation sf ck cl sep reg
  have fix := fun p hp=>(moves p hp).1
  refine ⟨δ,dp,?_⟩
  intro r s hr hs small J inst u apart cover
  have level (j:J) (q:OrientationCircle) : (u j).curve.map q∈K ∧ f ((u j).curve.map q)=r := by
    have m : (u j).curve.map q∈⋃ k,range (u k).curve.map := mem_iUnion.mpr ⟨j,mem_range_self q⟩
    rwa [cover] at m
  have time {t:ℝ} (h : |t|≤|s|) : t∈Ioo (-δ) δ := abs_lt.mp (h.trans_lt small)
  have band (j:J) (q:OrientationCircle) (t:ℝ) (ht:|t|≤|s|) : ((u j).curve.map q,t)∈T.source :=
    (tube _ ⟨(level j q).1,time ht⟩).1.1
  let v (j:J) := spinTransportedEmbeddedCircle T fix (u j) s (fun q=>band j q s le_rfl)
  have spin (j:J) : (v j).homology=(u j).homology :=
    h1_value_invariant_under_height_translation T fix (u j) s (fun q=>zero _ (level j q).1) (band j)
  have output (j:J) (q:OrientationCircle) : T ((u j).curve.map q,s)=((v j).curve.map q,s) :=
    Prod.ext rfl (fix _ (band j q s le_rfl))
  refine ⟨v,?_,?_,spin⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩ ⟨t,eq⟩
    have im : T ((u j).curve.map t,s)=T ((u i).curve.map q,s) := by rw [output,output,eq]
    have pre := T.toOpenPartialHomeomorph.injOn (band j t s le_rfl) (band i q s le_rfl) im
    exact Set.disjoint_left.mp (apart ne) (mem_range_self q) ⟨t,congrArg Prod.fst pre⟩
  · ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,q,rfl⟩
      have h := (moves _ (band j q s le_rfl)).2
      rw [output,(level j q).2] at h
      have incl := slab (a:=(v j).curve.map q) (by change f ((v j).curve.map q)∈Icc a b;rw [h];exact hs)
      have avoids := (tube ((u j).curve.map q,s) ⟨(level j q).1,time le_rfl⟩).2.1
      rw [output] at avoids
      exact ⟨incl.resolve_right avoids,h⟩
    · rintro ⟨yk,ylev⟩
      change f y=r+s at ylev
      have ty : (y,s)∈T.target := (tube _ ⟨yk,time le_rfl⟩).1.2
      let p := T.symm (y,s)
      have ps : p∈T.source := T.map_target ty
      have eq : T p=(y,s) := T.right_inv ty
      obtain ⟨p2,pf⟩ := moves p ps
      rw [eq] at p2 pf
      change s=p.2 at p2
      change f y=f p.1+p.2 at pf
      have pl : f p.1=r := by linarith
      obtain ⟨j,q,hit⟩ := mem_iUnion.mp (show p.1∈⋃ j,range (u j).curve.map by rw [cover];exact ⟨(slab (a:=p.1) (by change f p.1∈Icc a b;rw [pl];exact hr)).resolve_right (tube _ ⟨yk,time le_rfl⟩).2.2,pl⟩)
      have same : ((u j).curve.map q,s)=p := Prod.ext hit p2
      exact mem_iUnion.mpr ⟨j,q,(congrArg Prod.fst ((output j q).symm.trans ((congrArg T same).trans eq)))⟩
theorem h1_compact_regular_slab_preserves_spin {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {a b r₀ r₁:ℝ} (ck : IsCompact (f ⁻¹' Icc a b)) (reg : ∀y,f y∈Icc a b→spinSurfaceRegularAt f y)
    (h₀:r₀∈Icc a b) (h₁:r₁∈Icc a b) {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart u) (cover : (⋃ j,range (u j).curve.map)=f ⁻¹' {r₀}) :
    ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=f ⁻¹' {r₁} ∧
      ∀ j,(v j).homology=(u j).homology := by
  obtain ⟨δ,dp,step⟩ := h1_compact_regular_slab_single_step sf ck reg
  obtain ⟨n,large⟩ := exists_nat_gt (|r₁-r₀|/δ)
  let N:=n+1
  have np : 0<(N:ℝ) := by dsimp [N];positivity
  let d:=(r₁-r₀)/N
  let height (k:ℕ) := r₀+k*d
  have small : |d|<δ := by
    rw [show |d|=|r₁-r₀| / N by simp [d,abs_div,abs_of_pos np],div_lt_iff₀ np]
    have ne : (n:ℝ)<(N:ℝ) := by dsimp [N];norm_num
    linarith [(div_lt_iff₀ dp).mp (large.trans ne),mul_comm δ (N:ℝ)]
  have inside (k:ℕ) (hk:k≤N) : height k∈Icc a b := by
    have ratio : (k:ℝ)/N∈Icc (0:ℝ) 1 := ⟨div_nonneg (by positivity) np.le,(div_le_one np).mpr (by exact_mod_cast hk)⟩
    have v := (convex_Icc a b : Convex ℝ (Icc a b)) h₀ h₁ (sub_nonneg.mpr ratio.2) ratio.1 (sub_add_cancel _ _)
    have eq : height k=(1-(k:ℝ)/N)*r₀+((k:ℝ)/N)*r₁ := by dsimp [height,d];ring
    exact eq ▸ v
  have drive (k:ℕ) (bound:k≤N) : ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧
      (⋃ j,range (v j).curve.map)=f ⁻¹' {height k} ∧ ∀ j,(v j).homology=(u j).homology := by
    induction k with
    | zero => exact ⟨u,apart,by simpa [height] using cover,fun _=>rfl⟩
    | succ k ih =>
      have prev := (Nat.le_succ k).trans bound
      have eq : height (k+1)=height k+d := by dsimp [height];push_cast;ring
      obtain ⟨v,av,cv,sv⟩ := ih prev
      obtain ⟨w,aw,cw,sw⟩ := step (height k) d (inside k prev) (eq ▸ inside (k+1) bound) small J v av cv
      exact ⟨w,aw,eq ▸ cw,fun j=>(sw j).trans (sv j)⟩
  have last : height N=r₁ := by dsimp [height,d];field_simp;ring
  simpa only [last] using drive N le_rfl
theorem h1_separated_regular_slab_preserves_spin {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {K L:Set Y} {a b r₀ r₁:ℝ} (ck:IsCompact K) (cl:IsClosed L) (sep:Disjoint K L)
    (slab:f ⁻¹' Icc a b⊆K ∪ L) (reg:∀y∈K,spinSurfaceRegularAt f y)
    (h₀:r₀∈Icc a b) (h₁:r₁∈Icc a b) {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart u) (cover : (⋃ j,range (u j).curve.map)=K ∩ f ⁻¹' {r₀}) :
    ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {r₁} ∧
      ∀ j,(v j).homology=(u j).homology := by
  obtain ⟨δ,dp,step⟩ := h1_separated_regular_slab_single_step sf ck cl sep slab reg
  obtain ⟨n,large⟩ := exists_nat_gt (|r₁-r₀|/δ)
  let N:=n+1
  have np : 0<(N:ℝ) := by dsimp [N];positivity
  let d:=(r₁-r₀)/N
  let height (k:ℕ) := r₀+k*d
  have small : |d|<δ := by
    rw [show |d|=|r₁-r₀| / N by simp [d,abs_div,abs_of_pos np],div_lt_iff₀ np]
    have ne : (n:ℝ)<(N:ℝ) := by dsimp [N];norm_num
    linarith [(div_lt_iff₀ dp).mp (large.trans ne),mul_comm δ (N:ℝ)]
  have inside (k:ℕ) (hk:k≤N) : height k∈Icc a b := by
    have ratio : (k:ℝ)/N∈Icc (0:ℝ) 1 := ⟨div_nonneg (by positivity) np.le,(div_le_one np).mpr (by exact_mod_cast hk)⟩
    have v := (convex_Icc a b : Convex ℝ (Icc a b)) h₀ h₁ (sub_nonneg.mpr ratio.2) ratio.1 (sub_add_cancel _ _)
    have eq : height k=(1-(k:ℝ)/N)*r₀+((k:ℝ)/N)*r₁ := by dsimp [height,d];ring
    exact eq ▸ v
  have drive (k:ℕ) (bound:k≤N) : ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧
      (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {height k} ∧ ∀ j,(v j).homology=(u j).homology := by
    induction k with
    | zero => exact ⟨u,apart,by simpa [height] using cover,fun _=>rfl⟩
    | succ k ih =>
      have prev := (Nat.le_succ k).trans bound
      have eq : height (k+1)=height k+d := by dsimp [height];push_cast;ring
      obtain ⟨v,av,cv,sv⟩ := ih prev
      obtain ⟨w,aw,cw,sw⟩ := step (height k) d (inside k prev) (eq ▸ inside (k+1) bound) small J v av cv
      exact ⟨w,aw,eq ▸ cw,fun j=>(sw j).trans (sv j)⟩
  have last : height N=r₁ := by dsimp [height,d];field_simp;ring
  simpa only [last] using drive N le_rfl
theorem h1_critical_fiber_localization {f w:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    (sw:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ w) (bounds:∀y,w y∈Icc 0 1)
    {h η:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    {p:Y} (plateau:w =ᶠ[𝓝 p] 1)
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀s:ℝ,|s|<δ → ∀ z:geometricSingularH1 Y,
      h1RealizedOn {x:Y | f x=h+w x*s} z ↔ h1RealizedOn (f ⁻¹' {h+s}) z := by
  let k (x:Y):=1-w x
  have away:p∉tsupport k := notMem_tsupport_iff_eventuallyEq.mpr (plateau.mono (fun x hx=>by simp [k,hx]))
  obtain ⟨T,d,dp,tube,zero,move⟩:=spin_prescribed_height_translation sf (k:=k) (contMDiff_const.sub sw) compact (fun y m=>regular y m.1 (fun eq=>away (eq ▸ m.2)))
  refine ⟨min d η,lt_min dp positive,?_⟩
  intro s small z
  obtain ⟨sd,se⟩:=lt_min_iff.mp small
  have inner {v:ℝ} (hv:|v|≤|s|):h+v∈Icc (h-η) (h+η) := by
    have m:=abs_lt.mp (hv.trans_lt se)
    exact ⟨by linarith [m.1],by linarith [m.2]⟩
  apply h1_realized_slice_equivalence T (Q:=f ⁻¹' Icc (h-η) (h+η)) (s:=s)
  · intro x m
    change f x=h+w x*s at m
    change f x∈Icc _ _
    rw [m]
    apply inner
    rw [abs_mul,abs_of_nonneg (bounds x).1]
    exact mul_le_of_le_one_left (abs_nonneg s) (bounds x).2
  · intro x m
    change f x=h+s at m
    change f x∈Icc _ _
    rw [m]
    exact inner le_rfl
  · exact fun q qt=>(move q qt).1
  · exact fun y _=>zero y
  · exact fun x xq t ht=>tube ⟨xq,abs_lt.mp (ht.trans_lt sd)⟩
  · intro x xs
    change f x=h+w x*s ↔ f (T (x,s)).1=h+s
    rw [(move _ xs).2]
    change f x=h+w x*s ↔ f x+(1-w x)*s=h+s
    constructor <;> intro e <;> linarith
theorem h1_saddle_resolutions_reproduce_actual_fibers {f:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:geometricSingularH1 Y,
      (h1RealizedOn (spinSaddleResolvedFiber f h c a e true) z ↔ h1RealizedOn (f ⁻¹' {h+s*e}) z) ∧
      (h1RealizedOn (spinSaddleResolvedFiber f h c a e false) z ↔ h1RealizedOn (f ⁻¹' {h-s*e}) z) := by
  have sign : s=1 ∨ s= -1 := by
    have zz:(s-1)*(s+1)=0 := by nlinarith
    rcases mul_eq_zero.mp zz with z|z
    · left;linarith
    · right;linarith
  have as1:|s|=1 := by rcases sign with rfl|rfl <;> norm_num
  have nz:s≠0 := by intro eq;rw [eq,zero_mul] at ss;exact zero_ne_one ss
  obtain ⟨w,sw,bw,pw,iw,ow⟩:=spin_actual_saddle_weight c disk ap small pc center true
  obtain ⟨v,sv,bv,pv,iv,ov⟩:=spin_actual_saddle_weight c disk ap small pc center false
  obtain ⟨d,dp,plus⟩:=h1_critical_fiber_localization sf sw bw positive compact pw regular
  obtain ⟨k,kp,minus⟩:=h1_critical_fiber_localization sf sv bv positive compact pv regular
  refine ⟨min (min d k) (a^2),lt_min (lt_min dp kp) (sq_pos_of_pos ap),?_⟩
  intro e he z
  obtain ⟨ed,ek⟩:=lt_min_iff.mp (lt_min_iff.mp he.2).1
  have ea: e≤a^2 := (lt_min_iff.mp he.2).2.le
  have absS:|s*e|=e := by rw [abs_mul,as1,abs_of_pos he.1,one_mul]
  have P:=plus (s*e) (by rwa [absS]) z
  have M:=minus (-(s*e)) (by rwa [abs_neg,absS]) z
  rw [←sub_eq_add_neg] at M
  constructor
  · convert P using 2
    ext x
    by_cases xs:x∈c.source
    · simp only [spinSaddleResolvedFiber,mem_ofPred_eq,xs,not_true_eq_false,false_and,false_or,true_and,ite_true]
      rw [←spinSaddleGraph_level ap he.1 ea,model x xs,iw x xs]
      change _ ↔ h+s*((c x).re^2-(c x).im^2)=h+(spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)*(s*e)
      rw [add_right_inj,show (spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)*(s*e)=s*(e*(spinSaddleBump a (c x).im*spinSaddleBump (3*a) (c x).re)) by ring]
      exact (mul_right_inj' nz).symm
    · simp [spinSaddleResolvedFiber,xs,ow x xs]
  · convert M using 2
    ext x
    by_cases xs:x∈c.source
    · simp only [spinSaddleResolvedFiber,mem_ofPred_eq,xs,not_true_eq_false,false_and,false_or,true_and,Bool.false_eq_true,ite_false]
      rw [←spinSaddleGraph_level ap he.1 ea,model x xs,iv x xs]
      change _ ↔ h+s*((c x).re^2-(c x).im^2)=h+(spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)* -(s*e)
      rw [add_right_inj,show s*((c x).re^2-(c x).im^2)=(-s)*((c x).im^2-(c x).re^2) by ring,
        show (spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)* -(s*e)=(-s)*(e*(spinSaddleBump a (c x).re*spinSaddleBump (3*a) (c x).im)) by ring]
      exact (mul_right_inj' (neg_ne_zero.mpr nz)).symm
    · simp [spinSaddleResolvedFiber,xs,ov x xs]

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.h1_realized_slice_transport
#print axioms TwoAxisHelicoid.Paper.h1_realized_slice_equivalence
#print axioms TwoAxisHelicoid.Paper.h1_compact_regular_slab_single_step
#print axioms TwoAxisHelicoid.Paper.h1_separated_regular_slab_single_step
#print axioms TwoAxisHelicoid.Paper.h1_compact_regular_slab_preserves_spin
#print axioms TwoAxisHelicoid.Paper.h1_separated_regular_slab_preserves_spin
#print axioms TwoAxisHelicoid.Paper.h1_critical_fiber_localization
#print axioms TwoAxisHelicoid.Paper.h1_saddle_resolutions_reproduce_actual_fibers
