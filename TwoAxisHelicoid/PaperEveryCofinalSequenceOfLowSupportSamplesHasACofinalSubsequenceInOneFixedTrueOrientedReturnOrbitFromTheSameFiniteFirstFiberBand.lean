import TwoAxisHelicoid.PaperAroundEveryNonzeroCentralSingularityTheLowTurnsOfOneFixedPrimaryGapLeafForceACommonHandednessOnAllLowerSupportAndPreserveTheExactSamePositiveFiniteFullFiberRankForever
import Mathlib.Data.Fintype.Pigeonhole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
/-- A cofinal ordered band decomposition by exact one-turn bijections is equivalent to finitely many complete return histories. Every sequence tending to the bottom on the fiber has a subsequence at arbitrarily large turns of just one of these histories. -/
theorem an_exact_finite_ordered_fiber_band_transport_splits_the_entire_bottom_fiber_into_finitely_many_cofinal_true_return_orbits
    {X:Type*}(H:X→ℝ)(S:Set X)(R:X→X→Prop)(z:ℕ→X)(pos:∀i,0<H (z i))(dec:StrictAnti (H ∘ z))(null:Tendsto (H ∘ z) atTop (𝓝 0)):
    let B(i:ℕ):={x:X|x∈S ∧ H (z (i+1))≤H x ∧ H x<H (z i)}
    (B 0).Finite→(∀i,∃g:B i ≃ B (i+1),∀x,R x.val (g x).val)→
    (∀p∈S,H p<H (z 0)→∃i,p∈B i)→
    ∃T:B 0→ℕ→X,(∀v,T v 0=v.val) ∧ (∀v i,R (T v i) (T v (i+1))) ∧
      (∀i,∃e:B 0≃B i,∀v,T v i=(e v).val) ∧ (∀v,Tendsto (H ∘ T v) atTop (𝓝 0)) ∧
      ∀p:ℕ→X,(∀k,p k∈S ∧ H (p k)<H (z 0))→Tendsto (H ∘ p) atTop (𝓝 0)→
        ∃v:B 0,∃f g:ℕ→ℕ,StrictMono f ∧ Tendsto g atTop atTop ∧ ∀k,p (f k)=T v (g k):=by
  classical
  intro B fin steps complete
  choose G hG using steps
  let route:(i:ℕ)→ B 0 ≃ B i:=fun i=>Nat.rec (motive:=fun i=>B 0 ≃ B i) (Equiv.refl _) (fun j e=>e.trans (G j)) i
  let T:=fun (v:B 0)(i:ℕ)=>(route i v).val
  have member(v:B 0)(i:ℕ):T v i∈B i:=(route i v).property
  refine ⟨T,fun _=>rfl,fun v i=>hG i (route i v),fun i=>⟨route i,fun _=>rfl⟩,?_,?_⟩
  · intro v
    exact squeeze_zero (fun i=>(pos (i+1)).le.trans (member v i).2.1) (fun i=>(member v i).2.2.le) null
  · intro p pm lim
    choose k hk using fun j=>complete (p j) (pm j).1 (pm j).2
    let h:=fun j=>(route (k j)).symm ⟨p j,hk j⟩
    have ids(j:ℕ):p j=T (h j) (k j):=by
      dsimp only [T,h]
      rw [Equiv.apply_symm_apply]
    have high:Tendsto k atTop atTop:=by
      rw [tendsto_atTop]
      intro m
      filter_upwards [lim (Iio_mem_nhds (pos m))] with j hj
      change H (p j)<H (z m) at hj
      by_contra! low
      have ord: H (z m) ≤ H (z (k j+1)):=dec.antitone (by omega)
      exact (not_lt_of_ge (ord.trans (hk j).2.1)) hj
    let _ : Finite (B 0):=fin.to_subtype
    obtain ⟨v,infinite⟩:=Finite.exists_infinite_fiber h
    have many:∃ᶠ j in atTop,h j=v:=Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp infinite)
    obtain ⟨a,cof,matchAll⟩:=exists_seq_forall_of_frequently many
    obtain ⟨q,_,inc⟩:=strictMono_subseq_of_tendsto_atTop cof
    exact ⟨v,a ∘ q,k ∘ a ∘ q,inc,high.comp inc.tendsto_atTop,fun i=>by simpa only [Function.comp_apply,matchAll] using ids (a (q i))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_exact_finite_ordered_fiber_band_transport_splits_the_entire_bottom_fiber_into_finitely_many_cofinal_true_return_orbits
