import TwoAxisHelicoid.PaperNoFiniteSlabHypothesisIsNeededToTransportThePositiveFullOpenReturnRankOfOneOriginalMaterialSheetToAnotherAlongAnOrderedClosedLoop
import TwoAxisHelicoid.PaperReversingABasedMaterialPetalExactlyNegatesItsReturnHeightAtAReflectedFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval
theorem one_positive_material_return_of_a_specified_transverse_original_projected_loop_transfers_its_exact_full_open_sheet_rank_to_every_other_actual_lift_transverse_throughout_the_interval_between_them
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M]
    {Ω:Set ℂ}(op:IsOpen Ω)(X V:ℂ→E3)(Y N:M→E3)
    (embed:IsClosedEmbedding Y)(sx:ContDiffOn ℝ ∞ X Ω)(sv:ContDiffOn ℝ ∞ V Ω)
    (cn:Continuous N)(chart:∀p:M,let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀w,inner ℝ (fderiv ℝ (Y ∘ e.symm) (e p) w) (N p)=0)
    (γ:C(unitInterval,ℂ))(loop:γ 1=γ 0)(inside:∀t,γ t∈Ω)
    (u v:C(unitInterval,ℝ))(up:u 0<u 1)
    (uh:∀t,X (γ t)+u t • V (γ t)∈range Y)(vh:∀t,X (γ t)+v t • V (γ t)∈range Y)
    (angle:∀t b,b∈uIcc (u t) (v t) → ∀p,X (γ t)+b • V (γ t)=Y p → inner ℝ (V (γ t)) (N p)≠0):
    let E:=fun lo hi:ℝ=>{h:ℝ|h∈Ioo lo hi ∧ X (γ 0)+h • V (γ 0)∈range Y}
    (E (u 0) (u 1)).Finite → v 0<v 1 ∧ (E (v 0) (v 1)).Finite ∧
      Nat.card (E (u 0) (u 1))=Nat.card (E (v 0) (v 1)):=by
  intro E small
  let F:=fun t:unitInterval=>{b:ℝ|X (γ t)+b • V (γ t)∈range Y}
  have last:F 1=F 0:=by dsimp [F];rw [loop]
  have tracks(f:C(unitInterval,ℝ))(hit:∀t,f t∈F t)(inc:∀t,f t∈uIcc (u t) (v t))(t:unitInterval):
      ∃p,X (γ t)+f t • V (γ t)=Y p ∧ inner ℝ (V (γ t)) (N p)≠0:=by
    obtain ⟨p,eq⟩:=hit t
    exact ⟨p,eq.symm,angle _ _ (inc t) _ eq.symm⟩
  have TU:=tracks u uh (fun _=>left_mem_uIcc)
  have TV:=tracks v vh (fun _=>right_mem_uIcc)
  have count(f g:C(unitInterval,ℝ))(hf:∀t,f t∈F t)(hg:∀t,g t∈F t)(lt:∀t,f t<g t)
      (band:∀t,Icc (f t) (g t)⊆uIcc (u t) (v t)):
      let B:=fun t=>{h:ℝ|h∈Icc (f t) (g t) ∧ h∈F t}
      (B 0).Finite ∧ (B 1).Finite ∧ Nat.card (B 0)=Nat.card (B 1):=by
    intro B
    obtain ⟨_,cover,fin⟩:=physical_normal_strip_finite_cover op X V Y N embed sx sv cn chart γ.continuous inside f.continuous g.continuous lt hf hg (fun t b hb p hp=>angle t b (band t hb) p hp)
    let line:Path (0:unitInterval) 1:=⟨⟨id,continuous_id⟩,rfl,rfl⟩
    exact transported_strip_height_count B cover fin line
  have pos(f:C(unitInterval,ℝ))(hits:∀t,f t∈F t):f 1∈F 0:=last ▸ hits 1
  have child: v 0<v 1 ∧ (E (v 0) (v 1)).Finite ∧ Nat.card (E (u 0) (u 1))=Nat.card (E (v 0) (v 1)):=by
    rcases lt_trichotomy (u 0) (v 0) with low|same|hi
    · apply if_two_finite_ordered_closed_bands_have_equal_complete_cardinalities_at_the_ends_then_one_finite_positive_original_return_forces_the_other_to_advance_by_exactly_the_same_open_fiber_rank (F 0) (uh 0) (pos u uh) (vh 0) (pos v vh) up small
      have ord:∀t,u t<v t:=(physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart γ.continuous inside u.continuous v.continuous TU TV 0).2 low
      obtain ⟨left,right,eq⟩:=count u v uh vh ord (fun t=>(uIcc_of_le (ord t).le) ▸ Subset.rfl)
      dsimp only at left right eq
      rw [last] at right eq
      exact Or.inl ⟨(ord 0).le,(ord 1).le,left,right,eq⟩
    · have ident:=(physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart γ.continuous inside u.continuous v.continuous TU TV 0).1 same
      have one:u 1=v 1:=congrFun ident 1
      rw [←same,←one]
      exact ⟨up,small,rfl⟩
    · apply if_two_finite_ordered_closed_bands_have_equal_complete_cardinalities_at_the_ends_then_one_finite_positive_original_return_forces_the_other_to_advance_by_exactly_the_same_open_fiber_rank (F 0) (uh 0) (pos u uh) (vh 0) (pos v vh) up small
      have ord:∀t,v t<u t:=(physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart γ.continuous inside v.continuous u.continuous TV TU 0).2 hi
      obtain ⟨left,right,eq⟩:=count v u vh uh ord (fun t=>(uIcc_of_ge (ord t).le) ▸ Subset.rfl)
      dsimp only at left right eq
      rw [last] at right eq
      exact Or.inr ⟨(ord 0).le,(ord 1).le,left,right,eq⟩
  exact child
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_positive_material_return_of_a_specified_transverse_original_projected_loop_transfers_its_exact_full_open_sheet_rank_to_every_other_actual_lift_transverse_throughout_the_interval_between_them
