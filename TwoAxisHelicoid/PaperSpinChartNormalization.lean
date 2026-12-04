import TwoAxisHelicoid.PaperVaryingSpinChartMontel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter
open scoped Topology

variable {P I : Type*} [TopologicalSpace P] (G : SpinVaryingChartSystem P I)

theorem SpinVaryingChartSystem.scale {t : P} {f : I → ℂ → ℂ}
    (hf : G.Coefficients t f) (a : ℂ) : G.Coefficients t (fun i z=>a*f i z) := by
  refine ⟨fun i z hz=>analyticAt_const.mul (hf.1 i z hz),?_⟩
  intro i j z hz
  dsimp only
  rw [hf.2 i j z hz]
  ring

theorem spinTaylorCoefficient_const_mul (f : ℂ → ℂ) (a : ℂ) (m : ℕ) :
    spinTaylorCoefficient (fun z=>a*f z) m=a*spinTaylorCoefficient f m := by
  unfold spinTaylorCoefficient
  rw [show (fun z=>a*f z)=a • f by rfl,iteratedDeriv_const_smul_field]
  rw [smul_eq_mul,mul_div_assoc]

/-- Each chart can be read in a core chart using an actual transition with
uniformly bounded multiplier. This is purely a chart-cover condition. -/
def SpinVaryingChartSystem.CoreCover (K : I → Set ℂ) (C : ℝ) (t : P) : Prop :=
  ∀ i z,z∈G.domain i → ∃ j,z∈G.overlap t i j ∧ G.change t i j z∈K j ∧ ‖G.factor t i j z‖≤C

/-- Uniform normalization by the attained maximum on finitely many compact
cores. If the normalization factor is small, the normalized section retains
a fixed positive amount of its supremum at one actual core point. -/
theorem spinVaryingCharts_normalization [Finite I] (K : I → Set ℂ)
    (compact : ∀ i,IsCompact (K i)) (inside : ∀ i,K i⊆G.domain i)
    {C : ℝ} (pos : 0<C) {t : P} (cover : G.CoreCover K C t)
    (f : I → ℂ → ℂ) (hf : G.Coefficients t f) :
    ∃ a : ℝ,0<a ∧ a≤1 ∧
      (∀ i,MapsTo (fun z=>(a:ℂ)*f i z) (G.domain i) (closedBall 0 1)) ∧
      (a≤1/2 → ∃ i,∃ z∈K i,1/(2*C)≤‖(a:ℂ)*f i z‖) := by
  classical
  let V := ⋃ i,(fun z=>‖f i z‖) '' K i
  have cm : IsCompact V := isCompact_iUnion fun i=>(compact i).image_of_continuousOn
    (fun z hz=>(hf.1 i z (inside i hz)).continuousAt.norm.continuousWithinAt)
  obtain ⟨B,hB,maximum⟩ := (cm.insert 0).exists_isMaxOn (insert_nonempty 0 V) continuousOn_id
  have upper (z : ℝ) (hz : z∈insert 0 V) : z≤B := maximum hz
  have nonneg : 0≤B := upper 0 (mem_insert _ _)
  let a := (1+C*B)⁻¹
  have ap : 0<a := inv_pos.mpr (by positivity)
  have e : a*(1+C*B)=1 := inv_mul_cancel₀ (by positivity)
  have small : a≤1 := by nlinarith [mul_nonneg (mul_nonneg ap.le pos.le) nonneg]
  refine ⟨a,ap,small,?_,?_⟩
  · intro i z hz
    obtain ⟨j,hj,hK,hC⟩ := cover i z hz
    have bound : ‖f j (G.change t i j z)‖≤B := upper _ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨j,_,hK,rfl⟩))
    have total := mul_le_mul hC bound (norm_nonneg _) pos.le
    rw [←norm_mul,←hf.2 i j z hj] at total
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]
    nlinarith [mul_le_mul_of_nonneg_left total ap.le]
  · intro tiny
    have notZero : B≠0 := by rintro rfl; nlinarith
    have insideV := (mem_insert_iff.mp hB).resolve_left notZero
    obtain ⟨i,z,hz,point⟩ := mem_iUnion.mp insideV
    change ‖f i z‖=B at point
    refine ⟨i,z,hz,?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,point]
    apply (div_le_iff₀ (by positivity : 0<2*C)).mpr
    nlinarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinVaryingChartSystem.scale
#print axioms TwoAxisHelicoid.Paper.spinTaylorCoefficient_const_mul
#print axioms TwoAxisHelicoid.Paper.spinVaryingCharts_normalization

