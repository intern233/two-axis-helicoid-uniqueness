import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology ContDiff Manifold
theorem surgery_circle_two_intervals {H G : ℝ} (pos : 0<H) (posG : 0<G) :
    ∃ e : (Ico (0:ℝ) H ⊕ Ico (0:ℝ) G) ≃ OrientationCircle,
      (∀ q,e (Sum.inl q)=((q.val/(H+G):ℝ):OrientationCircle)) ∧
        ∀ q,e (Sum.inr q)=(((q.val+H)/(H+G):ℝ):OrientationCircle) := by
  let U := Ico (0:ℝ) H
  let V:=Ico (0:ℝ) G
  let enc : U ⊕ V → ℝ := Sum.elim Subtype.val (fun q=>q.val+H)
  have hp : 0<H+G := by linarith
  have range (v : U ⊕ V) : enc v∈Ico (0:ℝ) (H+G) := by
    rcases v with t|t
    · change t.val∈Ico (0:ℝ) (H+G)
      constructor <;> linarith [t.property.1,t.property.2]
    · change t.val+H∈Ico (0:ℝ) (H+G)
      constructor <;> linarith [t.property.1,t.property.2]
  have unit (v : U ⊕ V) : enc v/(H+G)∈Ico (0:ℝ) (0+1) :=
    ⟨div_nonneg (range v).1 hp.le,(div_lt_iff₀ hp).mpr (by simpa using (range v).2)⟩
  let par (v : U ⊕ V) : OrientationCircle := ((enc v/(H+G):ℝ):OrientationCircle)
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
    let q := t.val*(H+G)
    have x1 : t.val<1 := by simpa using t.property.2
    have qr : q ∈ Ico (0:ℝ) (H+G) := ⟨mul_nonneg t.property.1 hp.le,by
      dsimp [q];simpa using mul_lt_mul_of_pos_right x1 hp⟩
    have hit (v : U ⊕ V) (h : enc v=q) : par v=z := by
      change ((enc v/(H+G):ℝ):OrientationCircle)=z
      rw [h,show q/(H+G)=t.val by dsimp [q];field_simp]
      exact AddCircle.coe_equivIco
    by_cases h : q<H
    · exact ⟨Sum.inl ⟨q,qr.1,h⟩,hit _ rfl⟩
    · have mem : q-H ∈ V := ⟨by linarith,by linarith [qr.2]⟩
      exact ⟨Sum.inr ⟨_,mem⟩,hit _ (show q-H+H=q by ring)⟩
  exact ⟨Equiv.ofBijective par ⟨inj,sur⟩,fun _=>rfl,fun _=>rfl⟩


def surgeryReverseMark (s t:ℝ) : OrientationCircle := ((s-t:ℝ):OrientationCircle)

theorem surgery_reverse_cut (s δ:ℝ):
    spinCutExterior spinCircleParameter (surgeryReverseMark s) δ=spinCutExterior spinCircleParameter (spinShiftedParameter s) δ :=by
  have eq : surgeryReverseMark s '' Ioo (-2*δ) (2*δ)=spinShiftedParameter s '' Ioo (-2*δ) (2*δ):=by
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,congrArg (fun t:ℝ=>(t:OrientationCircle)) (by ring)⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,congrArg (fun t:ℝ=>(t:OrientationCircle)) (by ring)⟩
  simp only [spinCutExterior,eq]

def surgeryOpenArmReverse : Ioo (-1:ℝ) 2 ≃ Ioo (-1:ℝ) 2 :=
  { toFun:=fun t=>⟨1-t.val,by constructor <;> linarith [t.2.1,t.2.2]⟩
    invFun:=fun t=>⟨1-t.val,by constructor <;> linarith [t.2.1,t.2.2]⟩
    left_inv:=fun t=>Subtype.ext (by dsimp;ring)
    right_inv:=fun t=>Subtype.ext (by dsimp;ring) }

def surgeryClosedArcReverse (δ L:ℝ) : Icc (2*δ) (L-2*δ) ≃ Icc (2*δ) (L-2*δ) :=
  { toFun:=fun t=>⟨L-t.val,by constructor <;> linarith [t.2.1,t.2.2]⟩
    invFun:=fun t=>⟨L-t.val,by constructor <;> linarith [t.2.1,t.2.2]⟩
    left_inv:=fun t=>Subtype.ext (by dsimp;ring)
    right_inv:=fun t=>Subtype.ext (by dsimp;ring) }

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surgery_circle_two_intervals
#print axioms TwoAxisHelicoid.Paper.surgery_reverse_cut
