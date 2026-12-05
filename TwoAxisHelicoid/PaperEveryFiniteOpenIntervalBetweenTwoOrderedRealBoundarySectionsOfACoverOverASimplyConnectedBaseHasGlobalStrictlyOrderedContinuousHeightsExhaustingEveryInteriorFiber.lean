import TwoAxisHelicoid.PaperAProperFiniteCoverOverTheWholeSimplyConnectedParameterBaseHasFinitelyManyExhaustiveGlobalSheets
import Mathlib.Data.Finset.Sort
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem a_finite_open_interval_between_two_real_height_sections_of_a_cover_over_a_simply_connected_parameter_space_has_exactly_that_many_strictly_ordered_exhaustive_continuous_height_sections
    {K:Type*}[TopologicalSpace K][SimplyConnectedSpace K][LocallyPathConnectedSpace K]
    (A:K→Set ℝ)(u v:C(K,ℝ))(low:∀k,u k∈A k)(high:∀k,v k∈A k)(o:K){j:ℕ}:
    let D: Set (K×ℝ):={p|p.2∈A p.1}
    let p:=fun q:D=>q.val.1
    let E:=fun k=>{h:ℝ|h∈Ioo (u k) (v k) ∧ h∈A k}
    IsCoveringMap p → (E o).Finite → Nat.card (E o)=j →
      ∃g:Fin j→C(K,ℝ),(∀k,StrictMono (fun i=>g i k)) ∧ ∀k,Set.range (fun i=>g i k)=E k:=by
  classical
  intro D p E cov finite card
  let H:=fun (f:C(K,D))=>(⟨fun k=>(f k).val.2,continuous_snd.comp (continuous_subtype_val.comp f.continuous)⟩:C(K,ℝ))
  let sec:=fun (f:C(K,D))=>p ∘ f=ContinuousMap.id K
  have ext(f g:C(K,D))(fs:sec f)(gs:sec g)(k:K)(equal:H f k=H g k):f=g:=by
    have ep:f k=g k:=Subtype.ext (Prod.ext ((congrFun fs k).trans (congrFun gs k).symm) equal)
    exact (cov.existsUnique_continuousMap_lifts (ContinuousMap.id K) k (g k) (congrFun gs k)).unique ⟨ep,fs⟩ ⟨rfl,gs⟩
  have order(f g:C(K,D))(fs:sec f)(gs:sec g)(a:K)(lt:H f a<H g a)(b:K):H f b<H g b:=by
    by_contra! ge
    have c:= (H f).continuous.sub (H g).continuous
    obtain ⟨x,hx⟩:=intermediate_value_univ (f:=fun k=>H f k-H g k) a b c (show 0∈Icc (H f a-H g a) (H f b-H g b) from ⟨sub_nonpos.mpr lt.le,sub_nonneg.mpr ge⟩)
    have eq:=ext f g fs gs x (sub_eq_zero.mp hx)
    exact (lt_irrefl _) (eq ▸ lt)
  let L:C(K,D):=⟨fun k=>⟨(k,u k),low k⟩,by fun_prop⟩
  let R:C(K,D):=⟨fun k=>⟨(k,v k),high k⟩,by fun_prop⟩
  have make(k:K)(h:ℝ)(ok:h∈A k):∃f:C(K,D),sec f ∧ H f k=h:=by
    let q:D:=⟨(k,h),ok⟩
    obtain ⟨f,⟨start,fs⟩,_⟩:=cov.existsUnique_continuousMap_lifts (ContinuousMap.id K) k q rfl
    exact ⟨f,fs,congrArg (fun q:D=>q.val.2) start⟩
  choose pick good base using (fun t:E o=>make o t.val t.property.2)
  let S:=finite.toFinset
  have size:S.card=j:=by change (E o).ncard=j at card;rw [Set.ncard_eq_toFinset_card _ finite] at card;exact card
  let iso:=S.orderIsoOfFin size
  let loc:=fun i:Fin j=>(⟨(iso i).val,finite.mem_toFinset.mp (iso i).property⟩:E o)
  have cover0:Surjective loc:=by
    intro x
    let s:S:=⟨x.val,finite.mem_toFinset.mpr x.property⟩
    refine ⟨iso.symm s,Subtype.ext ?_⟩
    change (iso (iso.symm s)).val=s.val
    rw [iso.apply_symm_apply]
  let g:=fun i=>H (pick (loc i))
  refine ⟨g,?_,?_⟩
  · intro k i b ib
    apply order _ _ (good _) (good _) o _ k
    rw [base,base]
    exact iso.strictMono ib
  · intro k
    ext h
    constructor
    · rintro ⟨i,rfl⟩
      have l:=order L (pick (loc i)) rfl (good _) o (by change u o<H (pick (loc i)) o;rw [base];exact (loc i).property.1.1) k
      have r:=order (pick (loc i)) R (good _) rfl o (by change H (pick (loc i)) o<v o;rw [base];exact (loc i).property.1.2) k
      have h:=(pick (loc i) k).property
      change g i k∈A (p (pick (loc i) k)) at h
      rw [show p (pick (loc i) k)=k from congrFun (good _) k] at h
      exact ⟨⟨l,r⟩,h⟩
    · intro interior
      obtain ⟨f,fs,atK⟩:=make k h interior.2
      have l:=order L f rfl fs k (by change u k<H f k;rw [atK];exact interior.1.1) o
      have r:=order f R fs rfl k (by change H f k<v k;rw [atK];exact interior.1.2) o
      have oo: H f o∈A o:=by have x: H f o∈A (p (f o)):=(f o).property;rwa [show p (f o)=o from congrFun fs o] at x
      let t:E o:=⟨H f o,⟨l,r⟩,oo⟩
      obtain ⟨i,eq⟩:=cover0 t
      have same:pick (loc i)=f:=ext _ _ (good _) fs o (by rw [base,eq])
      exact ⟨i,by change H (pick (loc i)) k=h;rw [same,atK]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_open_interval_between_two_real_height_sections_of_a_cover_over_a_simply_connected_parameter_space_has_exactly_that_many_strictly_ordered_exhaustive_continuous_height_sections
