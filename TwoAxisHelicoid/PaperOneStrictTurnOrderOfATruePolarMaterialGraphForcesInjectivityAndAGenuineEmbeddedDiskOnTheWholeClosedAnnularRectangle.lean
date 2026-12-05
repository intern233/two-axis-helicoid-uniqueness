import TwoAxisHelicoid.PaperOneTurnOriginalLiftsAroundAnOffOriginSingularityHaveDistinctMaterialEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
private theorem ordered_radial_turns_separate_all_integer_shifts
    {f:ℝ→ℝ}{A B t:ℝ}(init:A≤t)(up:∀s∈Icc A (B-1),f s<f (s+1)):
    ∀k:ℕ,t+(k:ℝ)≤B → k≠0 → f t<f (t+k):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
    intro endpt _
    have inner:t+(k:ℝ)∈Icc A (B-1):=⟨by linarith only [init,Nat.cast_nonneg (α:=ℝ) k],by push_cast at endpt;linarith⟩
    have last:=up _ inner
    push_cast
    rw [←add_assoc]
    by_cases z:k=0
    · subst k;simpa using last
    · exact (ih (by linarith only [inner.2]) z).trans last

theorem one_strict_turn_order_of_a_genuine_continuous_circular_multigraph_makes_its_entire_closed_polar_rectangle_an_embedded_material_disk
    {M:Type*}[TopologicalSpace M][T2Space M](G:ℝ×ℝ→M)(P:M→ℂ)(h:M→ℝ)(c:ℂ)
    {lo hi A B:ℝ}(lp:0<lo):
    let D:=Icc lo hi ×ˢ Icc A B
    let E:=Icc lo hi ×ˢ Icc A (B-1)
    let H:=h ∘ G
    ContinuousOn G D → (∀z∈D,P (G z)=c+z.1 • orientationRay (z.2:OrientationCircle)) →
    ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) →
    IsEmbedding (fun z:D=>G z.val):=by
  intro D E H cg proj sign
  let _:CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  apply (Continuous.isClosedEmbedding _ _).isEmbedding
  · exact continuousOn_iff_continuous_domRestrict.mp cg
  · intro v w eq
    apply Subtype.ext
    have e:=add_left_cancel (((proj _ v.property).symm.trans (congrArg P eq)).trans (proj _ w.property))
    have posv:=lp.trans_le v.property.1.1
    have posw:=lp.trans_le w.property.1.1
    have rad:v.val.1=w.val.1:=by
      have normed:=congrArg norm e
      simpa only [norm_smul,Real.norm_of_nonneg posv.le,Real.norm_of_nonneg posw.le,orientationRay_norm,mul_one] using normed
    rw [rad] at e
    have eqray:= (smul_right_injective ℂ posw.ne') e
    have angle:(v.val.2:OrientationCircle)=(w.val.2:OrientationCircle):=
      orientationCircleHomeomorph.injective (Subtype.ext eqray)
    have comp (u z:D)(sr:u.val.1=z.val.1)(a:(u.val.2:OrientationCircle)=(z.val.2:OrientationCircle))
        (same:G u.val=G z.val)(lt:u.val.2<z.val.2):False:=by
      have za:((z.val.2-u.val.2:ℝ):OrientationCircle)=0:=by rw [AddCircle.coe_sub,a,sub_self]
      obtain ⟨k,sk⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp za
      have diff:(k:ℝ)=z.val.2-u.val.2:=by simpa only [zsmul_eq_mul,mul_one] using sk
      have kp:0≤k:=by exact_mod_cast (show (0:ℝ)≤(k:ℝ) by linarith)
      obtain ⟨j,rfl⟩:=Int.eq_ofNat_of_zero_le kp
      have shift:u.val.2+(j:ℝ)=z.val.2:=by push_cast at diff;linarith only [diff]
      have jne:j≠0:=by rintro rfl;simp at shift;linarith
      have mapped:H (u.val.1,u.val.2)=H (u.val.1,u.val.2+(j:ℝ)):=by
        rw [shift]
        have pair:(u.val.1,z.val.2)=z.val:=Prod.ext sr rfl
        rw [pair];exact congrArg h same
      rcases sign with up|dn
      · exact (ordered_radial_turns_separate_all_integer_shifts (f:=fun θ=>H (u.val.1,θ)) u.property.2.1
          (fun θ ht=>up (u.val.1,θ) ⟨u.property.1,ht⟩) j (shift ▸ z.property.2.2) jne).ne mapped
      · exact (ordered_radial_turns_separate_all_integer_shifts (f:=fun θ=>-H (u.val.1,θ)) u.property.2.1
          (fun θ ht=>neg_lt_neg (dn (u.val.1,θ) ⟨u.property.1,ht⟩)) j (shift ▸ z.property.2.2) jne).ne (congrArg Neg.neg mapped)
    apply Prod.ext rad
    exact le_antisymm (le_of_not_gt fun lt=>comp w v rad.symm angle.symm eq.symm lt)
      (le_of_not_gt fun lt=>comp v w rad angle eq lt)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_strict_turn_order_of_a_genuine_continuous_circular_multigraph_makes_its_entire_closed_polar_rectangle_an_embedded_material_disk
