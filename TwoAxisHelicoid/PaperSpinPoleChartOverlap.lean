import TwoAxisHelicoid.PaperOriginalSpinPoleCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {E : Y → Type*} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
variable {p : Y} (B : OriginalSpinPoleCharts E p I)

/-- Overlaps and fiber multipliers are read from the actual base chart and
spin line. On the marked chart the numerator represents the pole-cleared
section; on all the other charts it represents the regular section. -/
def OriginalSpinPoleCharts.overlap (i j : I) : Set ℂ :=
  {z | z∈(B.chart i).target ∧ (B.chart i).symm z∈(B.chart j).source}

def OriginalSpinPoleCharts.change (i j : I) (z : ℂ) : ℂ := B.chart j ((B.chart i).symm z)

def OriginalSpinPoleCharts.multiplier (n : ℕ) (i j : I) (z : ℂ) : ℂ := by
  classical
  let x := (B.chart i).symm z
  exact if i=j then 1 else B.power n i z / B.power n j (B.chart j x) * B.scalar i x (B.frame j x)

theorem OriginalSpinPoleCharts.read_change (i j : I) (x : Y) (v : E x) :
    B.scalar i x v=(B.scalar i x (B.frame j x))*(B.scalar j x v) := by
  have e := congrArg (B.scalar i x) (B.recover j x v)
  rw [map_smul,smul_eq_mul] at e
  exact e.symm.trans (mul_comm _ _)

theorem OriginalSpinPoleCharts.scaled_change (n : ℕ) (i j : I) (x : Y)
    (hi : x∈(B.chart i).source) (hj : x∈(B.chart j).source) (away : x≠p) (v : E x) :
    B.power n i (B.chart i x)*B.scalar i x v=B.multiplier n i j (B.chart i x)*
      (B.power n j (B.chart j x)*B.scalar j x v) := by
  classical
  by_cases eq : i=j
  · subst j
    simp [OriginalSpinPoleCharts.multiplier]
  · have nz := B.power_nz n j x hj away
    unfold OriginalSpinPoleCharts.multiplier
    simp only [eq,ite_false,(B.chart i).left_inv hi]
    rw [B.read_change i j x v]
    have frame := congrArg (fun y=>B.scalar i y (B.frame j y)) ((B.chart i).left_inv hi)
    rw [frame]
    field_simp

def OriginalSpinPoleCharts.singleFiberSystem (n : ℕ) : SpinVaryingChartSystem Unit I where
  domain i := (B.chart i).target
  open_domain i := (B.chart i).open_target
  overlap _ := B.overlap
  change _ := B.change
  factor _ := B.multiplier n
  in_source _ _ _ _ h := h.1
  in_target _ _ j _ h := (B.chart j).map_source h.2
  persistent _ _ _ _ h := Eventually.of_forall fun _=>h
  change_continuous _ _ _ _ _ := continuousAt_const
  factor_continuous _ _ _ _ _ := continuousAt_const

/-- Decoding finite coefficient numerators gives a well-defined original
fiber vector on any chart of the punctured surface. -/
theorem OriginalSpinPoleCharts.decode_agrees (n : ℕ) (f : I→ℂ→ℂ)
    (h : (B.singleFiberSystem n).Coefficients () f) (i j : I) (x : Y)
    (hi : x∈(B.chart i).source) (hj : x∈(B.chart j).source) (away : x≠p) :
    (f i (B.chart i x)/B.power n i (B.chart i x)) • B.frame i x=
      (f j (B.chart j x)/B.power n j (B.chart j x)) • B.frame j x := by
  classical
  by_cases eq : i=j
  · subst j
    rfl
  have ov : B.chart i x∈B.overlap i j := ⟨(B.chart i).map_source hi,by rwa [(B.chart i).left_inv hi]⟩
  have z := h.2 i j (B.chart i x) ov
  change f i (B.chart i x)=B.multiplier n i j (B.chart i x)*f j (B.change i j (B.chart i x)) at z
  simp only [OriginalSpinPoleCharts.change,OriginalSpinPoleCharts.multiplier,eq,ite_false,(B.chart i).left_inv hi] at z
  apply (B.scalar i x).injective
  rw [map_smul,map_smul,B.frame_read,smul_eq_mul,smul_eq_mul,mul_one,z]
  have frame := congrArg (fun y=>B.scalar i y (B.frame j y)) ((B.chart i).left_inv hi)
  rw [frame]
  field_simp [B.power_nz n i x hi away,B.power_nz n j x hj away]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.scaled_change
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.decode_agrees

