import TwoAxisHelicoid.PaperReversingABasedMaterialPetalExactlyNegatesItsReturnHeightAtAReflectedFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval
private theorem trimmed_fiber_card {F:Set ℝ}{u v:ℝ}(ord:u<v)(lo:u∈F)(hi:v∈F)(fin:{h:ℝ|h∈Icc u v ∧ h∈F}.Finite):
    {h:ℝ|h∈Ioo u v ∧ h∈F}.Finite ∧ Nat.card {h:ℝ|h∈Icc u v ∧ h∈F}=Nat.card {h:ℝ|h∈Ioo u v ∧ h∈F}+2:=by
  classical
  let E:={h:ℝ|h∈Ioo u v ∧ h∈F}
  have small:E.Finite:=fin.subset (fun _ h=>⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩)
  have a:u∉E:=by intro h;exact lt_irrefl u h.1.1
  have b:v∉insert u E:=by rintro (h|h);exact ord.ne h.symm;exact lt_irrefl v h.1.2
  have eq:{h:ℝ|h∈Icc u v ∧ h∈F}=insert v (insert u E):=by
    ext h
    constructor
    · intro m
      rcases eq_or_lt_of_le m.1.2 with rfl|k
      · exact mem_insert _ _
      rcases eq_or_lt_of_le m.1.1 with rfl|j
      · exact Or.inr (mem_insert _ _)
      · exact Or.inr (Or.inr ⟨⟨j,k⟩,m.2⟩)
    · rintro (rfl|rfl|m)
      · exact ⟨⟨ord.le,le_rfl⟩,hi⟩
      · exact ⟨⟨le_rfl,ord.le⟩,lo⟩
      · exact ⟨⟨m.1.1.le,m.1.2.le⟩,m.2⟩
  refine ⟨small,?_⟩
  change {h:ℝ|h∈Icc u v ∧ h∈F}.ncard=E.ncard+2
  rw [eq,Set.ncard_insert_of_notMem b (small.insert u),Set.ncard_insert_of_notMem a small]
theorem two_ordered_transverse_material_sheets_over_a_moving_planar_base_path_preserve_the_full_finite_open_original_fiber_rank_even_when_the_basepoints_differ
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M]
    {Ω:Set ℂ}(op:IsOpen Ω)(X V:ℂ→E3)(Y N:M→E3)
    (embed:IsClosedEmbedding Y)(sx:ContDiffOn ℝ ∞ X Ω)(sv:ContDiffOn ℝ ∞ V Ω)
    (cn:Continuous N)(chart:∀p:M,let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀w,inner ℝ (fderiv ℝ (Y ∘ e.symm) (e p) w) (N p)=0)
    (γ:C(unitInterval,ℂ))(inside:∀t,γ t∈Ω)(u v:C(unitInterval,ℝ))(start:u 0<v 0)
    (uh:∀t,X (γ t)+u t • V (γ t)∈range Y)(vh:∀t,X (γ t)+v t • V (γ t)∈range Y)
    (angle:∀t b,b∈uIcc (u t) (v t) → ∀p,X (γ t)+b • V (γ t)=Y p → inner ℝ (V (γ t)) (N p)≠0):
    let E:=fun t:unitInterval=>{h:ℝ|h∈Ioo (u t) (v t) ∧ X (γ t)+h • V (γ t)∈range Y}
    (∀t,u t<v t) ∧ (E 0).Finite ∧ (E 1).Finite ∧ Nat.card (E 0)=Nat.card (E 1):=by
  intro E
  let F:=fun t:unitInterval=>{b:ℝ|X (γ t)+b • V (γ t)∈range Y}
  have tracks(f:C(unitInterval,ℝ))(hit:∀t,f t∈F t)(inc:∀t,f t∈uIcc (u t) (v t))(t:unitInterval):
      ∃p,X (γ t)+f t • V (γ t)=Y p ∧ inner ℝ (V (γ t)) (N p)≠0:=by
    obtain ⟨p,eq⟩:=hit t
    exact ⟨p,eq.symm,angle _ _ (inc t) _ eq.symm⟩
  have ord:∀t,u t<v t:=(physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart γ.continuous inside u.continuous v.continuous
    (tracks u uh (fun _=>left_mem_uIcc)) (tracks v vh (fun _=>right_mem_uIcc)) 0).2 start
  obtain ⟨_,cover,fin⟩:=physical_normal_strip_finite_cover op X V Y N embed sx sv cn chart γ.continuous inside u.continuous v.continuous ord uh vh (fun t b hb p hp=>angle t b ((uIcc_of_le (ord t).le).symm ▸ hb) p hp)
  let B:=fun t:unitInterval=>{h:ℝ|h∈Icc (u t) (v t) ∧ h∈F t}
  let line:Path (0:unitInterval) 1:=⟨⟨id,continuous_id⟩,rfl,rfl⟩
  obtain ⟨fin0,fin1,count⟩:=transported_strip_height_count B cover fin line
  obtain ⟨lo,left⟩:=trimmed_fiber_card (ord 0) (F:=F 0) (uh 0) (vh 0) fin0
  obtain ⟨hi,right⟩:=trimmed_fiber_card (ord 1) (F:=F 1) (uh 1) (vh 1) fin1
  change Nat.card (B 0)=Nat.card (B 1) at count
  change Nat.card (B 0)=Nat.card (E 0)+2 at left
  change Nat.card (B 1)=Nat.card (E 1)+2 at right
  exact ⟨ord,lo,hi,by omega⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_ordered_transverse_material_sheets_over_a_moving_planar_base_path_preserve_the_full_finite_open_original_fiber_rank_even_when_the_basepoints_differ
