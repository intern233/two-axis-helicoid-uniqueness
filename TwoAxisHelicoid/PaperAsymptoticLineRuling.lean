import TwoAxisHelicoid.PaperAsymptoticLineCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000

theorem horizontal_line_axis_meeting_eq_ruling {p : ℝ} (hp : p≠0)
    {ℓ : Set E3} {v : E3} (line : IsLineWithDirection ℓ v)
    {h : ℝ} (height : ∀ x∈ℓ,x 2=h)
    {k : ℝ} (direction : v=k • coordinateToEuclidean ![Real.cos (h/p),Real.sin (h/p),0])
    (meets : (ℓ∩x3Axis).Nonempty) : ℓ=helicoidRuling p h := by
  obtain ⟨hv,A,hL⟩ := line
  obtain ⟨x,hx,s,hs⟩ := meets
  subst x
  have sh : s=h := height _ hx
  subst s
  obtain ⟨r0,hr0⟩ := hL ▸ hx
  dsimp only at hr0
  apply line_eq_of_subset ⟨hv,A,hL⟩ (helicoidRuling_line p h)
  rw [hL]
  rintro x ⟨r,rfl⟩
  refine ⟨(r-r0)*k,?_⟩
  have e : A+r • v=coordinateToEuclidean ![0,0,h]+(r-r0) • v := by
    rw [← hr0,sub_smul];abel
  change helicoidMap p ((r-r0)*k,h/p)=A+r • v
  rw [e,direction,smul_smul,← map_smul,← map_add]
  unfold helicoidMap
  congr 1
  ext j
  fin_cases j <;> simp [mul_div_cancel₀ h hp]

theorem paper_lemma_3_8_part1 {p : ℝ} (hp : p≠0)
    {ℓ : Set E3} {v : E3} (line : IsLineWithDirection ℓ v)
    (asymptote : DistTendsToZero ℓ (helicoidSurface p)) (notAxis : ℓ≠x3Axis)
    (meets : (ℓ∩x3Axis).Nonempty) : ∃ h : ℝ,ℓ=helicoidRuling p h ∧ ℓ⊆helicoidSurface p := by
  obtain ⟨h,hh,k,_,hd⟩ := (paper_asymptotic_line_classification hp line asymptote).resolve_left notAxis
  have eq:=horizontal_line_axis_meeting_eq_ruling hp line hh hd meets
  exact ⟨h,eq,eq.symm ▸ helicoidRuling_sub h⟩

theorem orthogonal_lines_ne {ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (orth : ⟪v₁,v₂⟫=0) : ℓ₁≠ℓ₂ := by
  intro he
  obtain ⟨hv,A,ha⟩ := h₁
  obtain ⟨hw,B,hb⟩ := h₂
  have p0 : A∈ℓ₂ := by rw [← he,ha];exact ⟨0,by simp⟩
  have p1 : A+v₁∈ℓ₂ := by rw [← he,ha];exact ⟨1,by simp⟩
  obtain ⟨s,hs⟩ := hb ▸ p0
  obtain ⟨t,ht⟩ := hb ▸ p1
  dsimp only at hs ht
  have ev : v₁=(t-s) • v₂ := by
    calc v₁=(A+v₁)-A := by abel
      _ = (B+t • v₂)-(B+s • v₂) := by rw [hs,ht]
      _ = (t-s) • v₂ := by rw [sub_smul];abel
  have non : t-s≠0 := fun h => hv (by rw [ev,h,zero_smul])
  rw [ev,real_inner_smul_left,real_inner_self_eq_norm_sq] at orth
  exact (mul_ne_zero non (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))) orth

theorem paper_lemma_3_8_part2 {p : ℝ} (hp : p≠0)
    {ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (a₁ : DistTendsToZero ℓ₁ (helicoidSurface p))
    (a₂ : DistTendsToZero ℓ₂ (helicoidSurface p))
    (meets : (ℓ₁∩ℓ₂).Nonempty) (orth : ⟪v₁,v₂⟫=0) :
    (ℓ₁=x3Axis ∧ ∃ h,ℓ₂=helicoidRuling p h) ∨
      (ℓ₂=x3Axis ∧ ∃ h,ℓ₁=helicoidRuling p h) := by
  have ne:=orthogonal_lines_ne h₁ h₂ orth
  rcases paper_asymptotic_line_classification hp h₁ a₁ with axis | ⟨h,hh,k,hk,hd⟩
  · have n2 : ℓ₂≠x3Axis := fun h2 => ne (axis.trans h2.symm)
    have mt : (ℓ₂∩x3Axis).Nonempty := by rw [← axis,inter_comm];exact meets
    obtain ⟨b,hb,_⟩ := paper_lemma_3_8_part1 hp h₂ a₂ n2 mt
    exact Or.inl ⟨axis,b,hb⟩
  · rcases paper_asymptotic_line_classification hp h₂ a₂ with axis | ⟨g,gg,l,hl,gd⟩
    · have n1 : ℓ₁≠x3Axis := fun h1 => ne (h1.trans axis.symm)
      have mt : (ℓ₁∩x3Axis).Nonempty := axis ▸ meets
      obtain ⟨b,hb,_⟩ := paper_lemma_3_8_part1 hp h₁ a₁ n1 mt
      exact Or.inr ⟨axis,b,hb⟩
    · obtain ⟨x,hx,hxx⟩ := meets
      have hg : h=g := (hh x hx).symm.trans (gg x hxx)
      subst g
      rw [hd,gd,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at orth
      have nr : ‖coordinateToEuclidean ![Real.cos (h/p),Real.sin (h/p),0]‖^2=1 := by
        rw [norm_coord_sq]
        simp [add_comm]
      rw [nr,mul_one] at orth
      exact (mul_ne_zero hk hl orth).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_lemma_3_8_part1
#print axioms TwoAxisHelicoid.Paper.paper_lemma_3_8_part2
