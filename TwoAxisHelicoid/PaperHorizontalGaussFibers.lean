import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

private theorem within_halfplane_patch_compact {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} {p : ℂ→M} (hp : ContinuousOn p {z : ℂ | 0≤z.re})
    (esc : ∀ L : ℝ,∃ R : ℝ,∀ z : ℂ,0≤z.re → R≤‖z‖ → L≤‖W (p z)‖) (L : ℝ) :
    ∃ K : Set M, IsCompact K ∧ ∀ z : ℂ,0≤z.re → ‖W (p z)‖≤L → p z∈K := by
  obtain ⟨R,hR⟩ := esc (L+1)
  let S := closedBall (0:ℂ) R ∩ {z : ℂ | 0≤z.re}
  have cs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_re)
  refine ⟨p '' S,cs.image_of_continuousOn (hp.mono inter_subset_right),?_⟩
  intro z h b
  refine ⟨z,⟨?_,h⟩,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  by_contra! nr
  linarith [hR z h nr.le]

/-- A different compact exceptional set may be used on each horizontal
level. This suffices for compactness of every bounded segment of that
individual level. Both Gauss patches include their finite boundaries. -/
theorem horizontal_fiber_compact_of_two_gauss_tails {M : Type*} [TopologicalSpace M]
    [T2Space M] {W : M→ℂ} (cW : Continuous W) {p q : ℂ→M}
    (cp : ContinuousOn p {z : ℂ | 0≤z.re}) (cq : ContinuousOn q {z : ℂ | 0≤z.re})
    (ep : ∀ L : ℝ,∃ R : ℝ,∀ z : ℂ,0≤z.re → R≤‖z‖ → L≤‖W (p z)‖)
    (eq : ∀ L : ℝ,∃ R : ℝ,∀ z : ℂ,0≤z.re → R≤‖z‖ → L≤‖W (q z)‖)
    (ends : ∀ c : ℝ, ∃ K : Set M,IsCompact K ∧ ∀ x : M,(W x).re=c → x∉K →
      x∈p '' {z : ℂ | 0≤z.re} ∪ q '' {z : ℂ | 0≤z.re}) (c L : ℝ) :
    IsCompact {x : M | (W x).re=c ∧ |(W x).im|≤L} := by
  obtain ⟨K,ck,tail⟩ := ends c
  obtain ⟨A,ca,ba⟩ := within_halfplane_patch_compact cp ep (|c|+L)
  obtain ⟨B,cb,bb⟩ := within_halfplane_patch_compact cq eq (|c|+L)
  have cl : IsClosed {x : M | (W x).re=c ∧ |(W x).im|≤L} :=
    (isClosed_eq (continuous_re.comp cW) continuous_const).inter
      (isClosed_le (continuous_im.comp cW).abs continuous_const)
  apply (ck.union (ca.union cb)).of_isClosed_subset cl
  intro x hx
  have b : ‖W x‖≤|c|+L := by
    have tri := norm_add_le (((W x).re:ℂ)) (((W x).im:ℂ)*I)
    rw [re_add_im] at tri
    simpa [hx.1] using tri.trans (add_le_add (le_refl _) (show ‖((W x).im:ℂ)*I‖≤L by simpa using hx.2))
  by_cases hk : x∈K
  · exact Or.inl hk
  rcases tail x hx.1 hk with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · exact Or.inr (Or.inl (ba z hz b))
  · exact Or.inr (Or.inr (bb z hz b))

/-- Two disjoint connected arms on the same physical height, each escaping
every bounded interval of conjugate height, occupy opposite directions. -/
theorem horizontal_arms_give_both_directions {a b : ℝ→ℝ}
    (ca : ContinuousOn a (Ici 0)) (cb : ContinuousOn b (Ici 0))
    (dis : Disjoint (a '' Ici 0) (b '' Ici 0))
    (ea : ∀ L : ℝ,∃ t : ℝ,0≤t ∧ L < |a t|)
    (eb : ∀ L : ℝ,∃ t : ℝ,0≤t ∧ L < |b t|) (L : ℝ) :
    (∃ v ∈ a '' Ici 0 ∪ b '' Ici 0,L<v) ∧ (∃ v ∈ a '' Ici 0 ∪ b '' Ici 0,v<L) := by
  have inter (u : ℝ) (a1 : ∃ t ∈ Ici (0:ℝ),a t≤u) (a2 : ∃ t ∈ Ici (0:ℝ),u≤a t)
      (b1 : ∃ t ∈ Ici (0:ℝ),b t≤u) (b2 : ∃ t ∈ Ici (0:ℝ),u≤b t) : False := by
    obtain ⟨s,hs,bs⟩ := a1
    obtain ⟨t,ht,bt⟩ := a2
    obtain ⟨v,hv,bv⟩ := b1
    obtain ⟨w,hw,bw⟩ := b2
    exact Set.disjoint_left.mp dis
      ((isPreconnected_Ici (a:=(0:ℝ))).intermediate_value hs ht ca ⟨bs,bt⟩)
      ((isPreconnected_Ici (a:=(0:ℝ))).intermediate_value hv hw cb ⟨bv,bw⟩)
  let D := |L|+|a 0|+|b 0|+1
  obtain ⟨s,hs,bs⟩ := ea D
  obtain ⟨t,ht,bt⟩ := eb D
  have dl : |L|<D := by dsimp [D]; linarith [abs_nonneg (a 0),abs_nonneg (b 0)]
  have da : |a 0|<D := by dsimp [D]; linarith [abs_nonneg L,abs_nonneg (b 0)]
  have db : |b 0|<D := by dsimp [D]; linarith [abs_nonneg L,abs_nonneg (a 0)]
  have zero : (0:ℝ)∈Ici 0 := (le_rfl : (0:ℝ)≤0)
  have am : a s∈a '' Ici 0 ∪ b '' Ici 0 := Or.inl ⟨s,hs,rfl⟩
  have bm : b t∈a '' Ici 0 ∪ b '' Ici 0 := Or.inr ⟨t,ht,rfl⟩
  rcases lt_abs.mp bs with as' | as' <;> rcases lt_abs.mp bt with bt' | bt'
  · exfalso
    exact inter D ⟨0,zero,(le_abs_self _).trans da.le⟩ ⟨s,hs,as'.le⟩
      ⟨0,zero,(le_abs_self _).trans db.le⟩ ⟨t,ht,bt'.le⟩
  · exact ⟨⟨a s,am,(le_abs_self L).trans_lt (dl.trans as')⟩,⟨b t,bm,by linarith [neg_le_abs L]⟩⟩
  · exact ⟨⟨b t,bm,(le_abs_self L).trans_lt (dl.trans bt')⟩,⟨a s,am,by linarith [neg_le_abs L]⟩⟩
  · exfalso
    exact inter (-D) ⟨s,hs,by linarith⟩ ⟨0,zero,by linarith [neg_le_abs (a 0)]⟩
      ⟨t,ht,by linarith⟩ ⟨0,zero,by linarith [neg_le_abs (b 0)]⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.horizontal_fiber_compact_of_two_gauss_tails
#print axioms TwoAxisHelicoid.Paper.horizontal_arms_give_both_directions
