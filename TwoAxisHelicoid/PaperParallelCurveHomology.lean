import TwoAxisHelicoid.PaperMovingRegularFiber
import TwoAxisHelicoid.PaperRegularNormalBandCharts
import TwoAxisHelicoid.PaperGeometricTransversalityInCollar

/-! The actual small parallels of an embedded curve carry the same singular
class, are injective, and have C1 real parametrizations. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y]

theorem SpinAnnularCollar.parallel_homotopic {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) :
    ContinuousMap.Homotopic u (K.parallel s hs) := by
  let A : unitInterval × OrientationCircle → OrientationCircle×ℝ := fun p=>(p.2,(p.1:ℝ)*s)
  have cc : Continuous A := by dsimp [A];fun_prop
  have src (p : unitInterval×OrientationCircle) : A p∈K.chart.source := by
    apply K.source
    refine ⟨mem_univ _,?_⟩
    change -1≤(p.1:ℝ)*s ∧ (p.1:ℝ)*s≤1
    have ab : |(p.1:ℝ)*s|≤1 := by rw [abs_mul,abs_of_nonneg p.1.property.1];calc
      (p.1:ℝ)*|s| ≤ 1*|s| := mul_le_mul_of_nonneg_right p.1.property.2 (abs_nonneg s)
      _ ≤ 1 := by simpa using abs_le.mpr hs
    exact abs_le.mp ab
  refine ⟨{ toFun := K.chart ∘ A
            continuous_toFun := continuous_iff_continuousAt.mpr (fun p=>(K.chart.continuousAt (src p)).comp cc.continuousAt)
            map_zero_left := fun t=>?_
            map_one_left := fun t=>?_ }⟩
  · simp [A,K.center]
  · simp [A,SpinAnnularCollar.parallel]

variable [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem SpinAnnularCollar.parallel_C1 {u : C(OrientationCircle,Y)} (K : SpinAnnularCollar u) (s : ℝ) (hs : s∈Icc (-1:ℝ) 1)
    (F : SpinThickMap Y) {δ : ℝ} (eq : ∀ p,K.chart p=F (p.1,δ*p.2))
    (reg : ∀ r : ℝ,spinCoordinateRegular (spinThickParameter F) ((r:ℂ)+((δ*s:ℝ):ℂ)*I)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter (K.parallel s hs)) := by
  let R := fun r : ℝ=>(r:ℂ)+((δ*s:ℝ):ℂ)*I
  have sr : ContDiff ℝ 1 R := Complex.ofRealCLM.contDiff.add contDiff_const
  intro t
  have same : ⇑(circleRealParameter (K.parallel s hs))=spinThickParameter F ∘ R := funext (spinCollar_parallel_parameter K s F eq)
  rw [same]
  exact (reg t).1.comp t sr.contMDiff.contMDiffAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinAnnularCollar.parallel_C1
