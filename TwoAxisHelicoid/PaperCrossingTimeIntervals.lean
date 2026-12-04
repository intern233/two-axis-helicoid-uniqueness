import TwoAxisHelicoid.PaperSelfCrossingComponentTangents

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

/-- Real times for the exterior closed interval and the interior open smoothing arc. -/
theorem spin_cut_interval_equiv {δ L : ℝ} (pos : 0 < δ) (small : 8*δ < L) :
    let A := selfCrossingExteriorDuration δ L
    let T := selfCrossingCurveDuration δ L
    ∃ e : (Icc (2*δ) (L-2*δ) ⊕ Ioo (-1:ℝ) 2) ≃ Ico (0:ℝ) T,
    (∀ q,(e (Sum.inl q)).val ∈ Icc 0 A ∧ δ*((e (Sum.inl q)).val+2)=q.val) ∧
    ∀ q,(e (Sum.inr q)).val∈Ioo A T ∧ (e (Sum.inr q)).val-A-1=q.val := by
  dsimp only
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
  let U := Ico (0:ℝ) T
  let par (v : J ⊕ K) : U := ⟨enc v,ran v⟩
  have inj : Function.Injective par := fun _ _ h=>encInj (congrArg Subtype.val h)
  have sur : Function.Surjective par := by
    intro x
    let q := x.val
    have qr : q∈Ico (0:ℝ) T := x.property
    by_cases ex : q≤A
    · have mem : δ*(q+2)∈J := by
        constructor <;> nlinarith [mul_nonneg pos.le qr.1,mul_nonneg pos.le (sub_nonneg.mpr ex)]
      refine ⟨Sum.inl ⟨_,mem⟩,Subtype.ext ?_⟩
      change δ*(q+2)/δ-2=q
      field_simp [pos.ne']
      ring
    · have mem : q-A-1 ∈ K := ⟨by linarith,by linarith [qr.2]⟩
      refine ⟨Sum.inr ⟨_,mem⟩,Subtype.ext ?_⟩
      change A+1+(q-A-1)=q
      ring
  exact ⟨Equiv.ofBijective par ⟨inj,sur⟩,fun q=>⟨exran q,extid q⟩,
    fun q=>⟨inran q,by change A+1+q.val-A-1=q.val;ring⟩⟩

/-- Divide a full circle into two half-open time intervals, assigning the seams once. -/
theorem spin_circle_two_halves {H : ℝ} (pos : 0<H) :
    ∃ e : (Ico (0:ℝ) H ⊕ Ico (0:ℝ) H) ≃ OrientationCircle,
      (∀ q,e (Sum.inl q)=((q.val/(2*H):ℝ):OrientationCircle)) ∧
        ∀ q,e (Sum.inr q)=(((q.val+H)/(2*H):ℝ):OrientationCircle) := by
  let U := Ico (0:ℝ) H
  let enc : U ⊕ U → ℝ := Sum.elim Subtype.val (fun q=>q.val+H)
  have hp : 0<2*H := by linarith
  have range (v : U ⊕ U) : enc v∈Ico (0:ℝ) (2*H) := by
    rcases v with t|t
    · change t.val∈Ico (0:ℝ) (2*H)
      constructor <;> linarith [t.property.1,t.property.2]
    · change t.val+H∈Ico (0:ℝ) (2*H)
      constructor <;> linarith [t.property.1,t.property.2]
  have unit (v : U ⊕ U) : enc v/(2*H)∈Ico (0:ℝ) (0+1) :=
    ⟨div_nonneg (range v).1 hp.le,(div_lt_iff₀ hp).mpr (by simpa using (range v).2)⟩
  let par (v : U ⊕ U) : OrientationCircle := ((enc v/(2*H):ℝ):OrientationCircle)
  have inj : Function.Injective par := by
    intro x y h
    have eq := (div_left_inj' hp.ne').mp
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (unit x) (unit y)).mp h)
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change x.val=y.val+H at eq
      exfalso;linarith [x.property.2,y.property.1]
    · change x.val+H=y.val at eq
      exfalso;linarith [x.property.1,y.property.2]
    · change x.val+H=y.val+H at eq
      exact congrArg Sum.inr (Subtype.ext (add_right_cancel eq))
  have sur : Function.Surjective par := by
    intro z
    let t := AddCircle.equivIco (1:ℝ) 0 z
    let q := t.val*(2*H)
    have x1 : t.val<1 := by simpa using t.property.2
    have qr : q ∈ Ico (0:ℝ) (2*H) := ⟨mul_nonneg t.property.1 hp.le,by
      dsimp [q];simpa using mul_lt_mul_of_pos_right x1 hp⟩
    have hit (v : U ⊕ U) (h : enc v=q) : par v=z := by
      change ((enc v/(2*H):ℝ):OrientationCircle)=z
      rw [h,show q/(2*H)=t.val by dsimp [q];field_simp]
      exact AddCircle.coe_equivIco
    by_cases h : q<H
    · exact ⟨Sum.inl ⟨q,qr.1,h⟩,hit _ rfl⟩
    · have mem : q-H ∈ U := ⟨by linarith,by linarith [qr.2]⟩
      exact ⟨Sum.inr ⟨_,mem⟩,hit _ (show q-H+H=q by ring)⟩
  exact ⟨Equiv.ofBijective par ⟨inj,sur⟩,fun _=>rfl,fun _=>rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cut_interval_equiv
#print axioms TwoAxisHelicoid.Paper.spin_circle_two_halves
