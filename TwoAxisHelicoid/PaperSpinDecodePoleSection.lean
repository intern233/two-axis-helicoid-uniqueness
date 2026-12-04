import TwoAxisHelicoid.PaperSpinPoleChartOverlap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {E : Y → Type*} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
variable {p : Y} (B : OriginalSpinPoleCharts E p I)

def OriginalSpinPoleCharts.decode (n : ℕ) (f : I→ℂ→ℂ) (x : Y) : E x := by
  classical
  let i := (B.cover x).choose
  exact if x=p then 0 else (f i (B.chart i x)/B.power n i (B.chart i x)) • B.frame i x

theorem OriginalSpinPoleCharts.decode_at (n : ℕ) (f : I→ℂ→ℂ)
    (hf : (B.singleFiberSystem n).Coefficients () f) (i : I) (x : Y)
    (hx : x∈(B.chart i).source) (away : x≠p) :
    B.decode n f x=(f i (B.chart i x)/B.power n i (B.chart i x)) • B.frame i x := by
  classical
  unfold OriginalSpinPoleCharts.decode
  rw [ite_eq_right away]
  exact B.decode_agrees n f hf _ i x (B.cover x).choose_spec hx away

/-- The global section reconstructed from an actual system of analytic
coefficients has the required holomorphic germ off the pole, is zero at the
puncture, and recovers the precise specified numerator at the pole. -/
theorem OriginalSpinPoleCharts.decode_pole_germ [T1Space Y] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] (n : ℕ) (f : I→ℂ→ℂ)
    (hf : (B.singleFiberSystem n).Coefficients () f) :
    B.decode n f p=0 ∧
    (∀ x,x≠p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,B.decode n f y⟩ : TotalSpace ℂ E)) x) ∧
    AnalyticAt ℂ (f B.mark) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ),
        B.decode n f ((B.chart B.mark).symm z)=(f B.mark z/z^n) • B.frame B.mark ((B.chart B.mark).symm z) := by
  classical
  have origin : (0:ℂ)∈(B.chart B.mark).target := B.origin ▸ (B.chart B.mark).map_source B.center
  refine ⟨by simp [OriginalSpinPoleCharts.decode],?_,hf.1 B.mark 0 origin,?_⟩
  · intro x away
    obtain ⟨i,hi⟩ := B.cover x
    have localHol := B.write_analytic i x hi (fun z=>f i z/B.power n i z)
      ((hf.1 i _ ((B.chart i).map_source hi)).div (B.power_holomorphic n i _) (B.power_nz n i x hi away))
    apply localHol.congr_of_eventuallyEq
    filter_upwards [(B.chart i).open_source.mem_nhds hi,eventually_ne_nhds away] with y hy ne
    exact congrArg (fun a : E y=>(⟨y,a⟩ : TotalSpace ℂ E)) (B.decode_at n f hf i y hy ne)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((B.chart B.mark).open_target.mem_nhds origin),self_mem_nhdsWithin] with z hz zn
    let d := B.chart B.mark
    have away : d.symm z≠p := by
      intro eq
      exact zn (((d.right_inv hz).symm.trans (congrArg d eq)).trans B.origin)
    have eq := B.decode_at n f hf B.mark (d.symm z) (d.map_target hz) away
    change B.decode n f (d.symm z)=(f B.mark z/z^n) • B.frame B.mark (d.symm z)
    simpa only [d,(B.chart B.mark).right_inv hz,OriginalSpinPoleCharts.power,ite_true] using eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.decode_pole_germ

