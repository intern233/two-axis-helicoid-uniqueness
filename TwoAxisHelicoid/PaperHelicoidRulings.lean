import TwoAxisHelicoid.PaperStandardPosition

/-! The remaining incidence and representation-independence clauses of
Definition-Lemma 2.3, expressed for actual lines in Euclidean space. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

theorem helicoidRuling_eq_height_slice {p : ℝ} (hp : p≠0) (h : ℝ) :
    helicoidRuling p h = helicoidSurface p ∩ {x | WithLp.ofLp x 2 = h} := by
  ext x
  constructor
  · intro hx
    exact ⟨helicoidRuling_sub h hx,helicoidRuling_height hp hx⟩
  · rintro ⟨⟨⟨r,θ⟩,rfl⟩,height⟩
    have hθ : θ=h/p := by
      change p*θ=h at height
      apply (eq_div_iff hp).mpr
      simpa only [mul_comm] using height
    exact ⟨r,by simp only [hθ]⟩

theorem helicoidRuling_disjoint {p : ℝ} (hp : p≠0) {h k : ℝ} (hne : h≠k) :
    Disjoint (helicoidRuling p h) (helicoidRuling p k) := by
  apply Set.disjoint_left.mpr
  intro x hx hk
  exact hne ((helicoidRuling_height hp hx).symm.trans (helicoidRuling_height hp hk))

theorem helicoidRuling_axis_intersection {p : ℝ} (hp : p≠0) (h : ℝ) :
    x3Axis ∩ helicoidRuling p h = {coordinateToEuclidean ![0,0,h]} := by
  ext x
  constructor
  · rintro ⟨⟨s,rfl⟩,hx⟩
    have hh := helicoidRuling_height hp hx
    change s=h at hh
    simp only [hh,mem_singleton_iff]
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    refine ⟨⟨h,rfl⟩,⟨0,?_⟩⟩
    simp [helicoidMap,mul_div_cancel₀ h hp]

theorem helicoidRuling_ne_axis {p : ℝ} (hp : p≠0) (h : ℝ) :
    helicoidRuling p h ≠ x3Axis := by
  intro eq
  have hx : coordinateToEuclidean ![0,0,h+1] ∈ helicoidRuling p h := by
    rw [eq]
    exact ⟨h+1,rfl⟩
  have hh := helicoidRuling_height hp hx
  change h+1=h at hh
  linarith

theorem helicoidRuling_parameter_injective {p : ℝ} (hp : p≠0) :
    Function.Injective (helicoidRuling p) := by
  intro h k eq
  have hx : helicoidMap p (0,h/p) ∈ helicoidRuling p h := ⟨0,rfl⟩
  exact (helicoidRuling_height hp hx).symm.trans
    (helicoidRuling_height hp (eq ▸ hx))

/-- An isometry between helicoids sends each ruling to one uniquely
determined ruling, with no orientation restriction on the isometry. -/
theorem helicoid_isometry_ruling {p q : ℝ} (hp : p≠0) (hq : q≠0)
    (V : E3 ≃ᵢ E3) (hV : V '' helicoidSurface p=helicoidSurface q) (h : ℝ) :
    ∃! k : ℝ, V '' helicoidRuling p h=helicoidRuling q k := by
  have sub : V '' helicoidRuling p h ⊆ helicoidSurface q := by
    rw [← hV]
    exact image_mono (helicoidRuling_sub h)
  rcases helicoid_line_cases hq (line_isometry V (helicoidRuling_line p h)) sub with axis | ⟨k,hk⟩
  · have same := axis.trans (helicoid_isometry_axis hq hp V hV).symm
    exact (helicoidRuling_ne_axis hp h (V.injective.image_injective same)).elim
  · refine ⟨k,hk,?_⟩
    intro j hj
    exact helicoidRuling_parameter_injective hq (hj.symm.trans hk)

/-- The geometric axis does not depend on the presentation `U(H_p)`. -/
theorem helicoid_axis_representation_independent {p q : ℝ} (hp : p≠0) (hq : q≠0)
    (U V : E3 ≃ᵢ E3) (same : U '' helicoidSurface p=V '' helicoidSurface q) :
    U '' x3Axis=V '' x3Axis := by
  let W := U.trans V.symm
  have wh : W '' helicoidSurface p=helicoidSurface q := by
    change (fun x => V.symm (U x)) '' helicoidSurface p=helicoidSurface q
    rw [← Set.image_image V.symm U (helicoidSurface p),same,Set.image_image]
    simp
  have axis := helicoid_isometry_axis hq hp W wh
  have back := congrArg (fun S : Set E3 => V '' S) axis
  simpa only [image_image,IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply,
    Function.comp_def,W] using back

/-- The entire family of geometric rulings is likewise independent of
the chosen nonzero signed pitch and Euclidean placement. -/
theorem helicoid_rulings_representation_independent {p q : ℝ} (hp : p≠0) (hq : q≠0)
    (U V : E3 ≃ᵢ E3) (same : U '' helicoidSurface p=V '' helicoidSurface q) :
    range (fun h : ℝ => U '' helicoidRuling p h)=
      range (fun k : ℝ => V '' helicoidRuling q k) := by
  have step {p q : ℝ} (hp : p≠0) (hq : q≠0) (U V : E3 ≃ᵢ E3)
      (same : U '' helicoidSurface p=V '' helicoidSurface q) (h : ℝ) :
      ∃ k, U '' helicoidRuling p h=V '' helicoidRuling q k := by
    let W := U.trans V.symm
    have wh : W '' helicoidSurface p=helicoidSurface q := by
      change (fun x => V.symm (U x)) '' helicoidSurface p=helicoidSurface q
      rw [← Set.image_image V.symm U (helicoidSurface p),same,Set.image_image]
      simp
    obtain ⟨k,hk,_⟩ := helicoid_isometry_ruling hp hq W wh h
    refine ⟨k,?_⟩
    have back := congrArg (fun S : Set E3 => V '' S) hk
    simpa only [image_image,IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply,
      Function.comp_def,W] using back
  apply Subset.antisymm
  · rintro _ ⟨h,rfl⟩
    obtain ⟨k,hk⟩ := step hp hq U V same h
    exact ⟨k,hk.symm⟩
  · rintro _ ⟨k,rfl⟩
    obtain ⟨h,hh⟩ := step hq hp V U same.symm k
    exact ⟨h,hh.symm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoid_isometry_ruling
#print axioms TwoAxisHelicoid.Paper.helicoid_axis_representation_independent
#print axioms TwoAxisHelicoid.Paper.helicoid_rulings_representation_independent
