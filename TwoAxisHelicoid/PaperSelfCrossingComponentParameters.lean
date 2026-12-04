import TwoAxisHelicoid.PaperSelfCrossingComponentTangents

/-! Match the parameters, with both seam endpoints, of a reconnected circle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set
open scoped Topology

/-- A smoothed self-crossing component has exactly one parameter for each retained
old point and each open smoothing parameter. The equalities refer to its actual map. -/
theorem selfCrossingComponent_parameter_equivalence {Y : Type} [TopologicalSpace Y]
    (w : C(OrientationCircle,Y)) (g k : ℝ → Y) {δ L : ℝ} (pos : 0 < δ) (small : 8*δ < L)
    (values : ∀ t∈Icc (0:ℝ) 1,w (t : OrientationCircle) =
      selfCrossingComponentTimeline g k δ L (selfCrossingCurveDuration δ L*t)) :
    ∃ e : (Icc (2*δ) (L-2*δ) ⊕ Ioo (-1:ℝ) 2) ≃ OrientationCircle,
      (∀ t,w (e (Sum.inl t)) = g t.val) ∧ ∀ t,w (e (Sum.inr t)) = k t.val := by
  let A := selfCrossingExteriorDuration δ L
  let T := selfCrossingCurveDuration δ L
  let J := Icc (2*δ) (L-2*δ)
  let K := Ioo (-1:ℝ) 2
  have len : δ*(A+4)=L := by unfold A selfCrossingExteriorDuration;field_simp [pos.ne'];ring
  have tt : T = A+3 := rfl
  have ap : 0 < A := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have tp : 0<T := by linarith
  let ext := fun t : J => t.val/δ-2
  let inn := fun t : K => A+1+t.val
  have extid (t : J) : δ*(ext t+2)=t.val := by dsimp [ext];field_simp [pos.ne'];ring
  have exran (t : J) : ext t∈Icc (0:ℝ) A := by
    change 0 ≤ t.val/δ-2 ∧ t.val/δ-2 ≤ A
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ pos).mpr (by linarith [t.property.1]))
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ pos).mpr
      nlinarith [t.property.2]
  have inran (t : K) : inn t∈Ioo A T := by
    dsimp [inn]
    constructor <;> linarith [t.property.1,t.property.2]
  let enc := Sum.elim ext inn
  have ran (v : J ⊕ K) : enc v∈Ico (0:ℝ) T := by
    cases v with
    | inl t => exact ⟨(exran t).1,lt_of_le_of_lt (exran t).2 (by linarith)⟩
    | inr t => exact ⟨(ap.trans (inran t).1).le,(inran t).2⟩
  have encInj : Function.Injective enc := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have e : ext x=ext y := h
        exact congrArg Sum.inl (Subtype.ext ((extid x).symm.trans ((congrArg (fun q : ℝ=>δ*(q+2)) e).trans (extid y))))
      | inr y =>
        have e : ext x=inn y := h
        exact ((not_lt_of_ge (exran x).2) (e ▸ (inran y).1)).elim
    | inr x =>
      cases y with
      | inl y =>
        have e : inn x=ext y := h
        exact ((not_lt_of_ge (exran y).2) (e ▸ (inran x).1)).elim
      | inr y =>
        have e : A+1+x.val=A+1+y.val := h
        exact congrArg Sum.inr (Subtype.ext (add_left_cancel e))
  let par := fun v : J ⊕ K => ((enc v / T : ℝ) : OrientationCircle)
  have normalized (v : J ⊕ K) : enc v/T∈Ico (0:ℝ) (0+1) := by
    exact ⟨div_nonneg (ran v).1 tp.le,(div_lt_iff₀ tp).mpr (by simpa using (ran v).2)⟩
  have pinj : Function.Injective par := by
    intro x y eq
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (normalized x) (normalized y)).mp eq
    exact encInj ((div_left_inj' tp.ne').mp e)
  have psur : Function.Surjective par := by
    intro z
    let x := AddCircle.equivIco (1:ℝ) 0 z
    let q := x.val*T
    have x0 : 0 ≤ x.val := x.property.1
    have x1 : x.val < 1 := by simpa using x.property.2
    have qr : q∈Ico (0:ℝ) T := ⟨mul_nonneg x0 tp.le,by
      dsimp [q];simpa using mul_lt_mul_of_pos_right x1 tp⟩
    have hit (v : J ⊕ K) (h : enc v = q) : par v = z := by
      change ((enc v/T : ℝ) : OrientationCircle) = z
      rw [h,show q/T = x.val by dsimp [q];field_simp]
      exact AddCircle.coe_equivIco
    by_cases ex : q≤A
    · have mem : δ*(q+2)∈J := by
        constructor <;> nlinarith [mul_nonneg pos.le qr.1,mul_nonneg pos.le (sub_nonneg.mpr ex)]
      refine ⟨Sum.inl ⟨_,mem⟩,hit _ ?_⟩
      change δ*(q+2)/δ-2=q
      field_simp [pos.ne']
      ring
    · have mem : q-A-1 ∈ K := ⟨by linarith,by linarith [qr.2]⟩
      refine ⟨Sum.inr ⟨_,mem⟩,hit _ ?_⟩
      change A+1+(q-A-1)=q
      ring
  let e := Equiv.ofBijective par ⟨pinj,psur⟩
  have val (v : J ⊕ K) : w (e v) = selfCrossingComponentTimeline g k δ L (enc v) := by
    change w ((enc v/T:ℝ):OrientationCircle) = _
    have ed : T*(enc v/T)=enc v := by field_simp [tp.ne']
    simpa only [show selfCrossingCurveDuration δ L = T from rfl,ed] using
      values (enc v/T) ⟨(normalized v).1,by linarith [(normalized v).2]⟩
  refine ⟨e,?_,?_⟩
  · intro t
    rw [val]
    change (if ext t ≤ A then _ else _) = _
    rw [ite_eq_left (exran t).2]
    exact congrArg g (extid t)
  · intro t
    rw [val]
    change (if inn t ≤ A then _ else if inn t ≤ A+3 then _ else _) = _
    rw [ite_eq_right (not_le.mpr (inran t).1),ite_eq_left (show inn t ≤ A+3 by linarith [(inran t).2])]
    apply congrArg k
    change A+1+t.val-A-1=t.val
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.selfCrossingComponent_parameter_equivalence
