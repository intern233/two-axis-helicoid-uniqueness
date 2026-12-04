import TwoAxisHelicoid.PaperSpinSimpleMorseDefiner
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinLevelMotionSmooth (F : Y × ℝ→Y) : Prop :=
    ∀ y:Y,∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI Rplane ∞ F p

def spinLevelChartShift (F : Y × ℝ→Y) (a:Y) (b:Y→ℝ) (v:ℂ) (p:Y × ℝ) : Y := by
  classical
  let c:=chartAt ℂ a
  exact if b p.1=0 then F p else c.symm (c (F p)+(p.2*b p.1) • v)

theorem spin_level_chart_shift_smooth {F : Y × ℝ→Y} (base : ∀y,F (y,0)=y)
    (sF : spinLevelMotionSmooth F) (a:Y) {b:Y→ℝ} (sb : ContMDiff Rplane 𝓘(ℝ) ∞ b) (v:ℂ)
    (sup : tsupport b⊆(chartAt ℂ a).source) :
    (∀ y,spinLevelChartShift F a b v (y,0)=y) ∧ spinLevelMotionSmooth (spinLevelChartShift F a b v) := by
  classical
  let c:=chartAt ℂ a
  have anchor (y:Y) : spinLevelChartShift F a b v (y,0)=y := by
    by_cases z : b y=0
    · simp [spinLevelChartShift,z,base]
    · simpa [spinLevelChartShift,z,base] using c.left_inv (sup (subset_tsupport b z))
  refine ⟨anchor,?_⟩
  intro y
  by_cases ys : y∈tsupport b
  · have fs : F (y,0)∈c.source := by rw [base];exact sup ys
    let P (p : Y × ℝ) := c (F p)+(p.2*b p.1) • v
    have sc : ∀ᶠ p in 𝓝 (y,(0:ℝ)),F p∈c.source :=
      (sF y).self_of_nhds.continuousAt (c.open_source.mem_nhds fs)
    have sp : ∀ᶠ p in 𝓝 (y,(0:ℝ)),ContMDiffAt PI Rplane ∞ P p := by
      filter_upwards [sF y,sc] with p hp hpc
      exact ((smoothSurfaceChart_at a hpc).comp p hp).add ((contMDiffAt_snd.mul (sb.contMDiffAt.comp p contMDiffAt_fst)).smul contMDiffAt_const)
    have ps : P (y,0)∈c.target := by simpa [P] using c.map_source fs
    have tar : ∀ᶠ p in 𝓝 (y,(0:ℝ)),P p∈c.target := sp.self_of_nhds.continuousAt (c.open_target.mem_nhds ps)
    have eq : spinLevelChartShift F a b v =ᶠ[𝓝 (y,0)] c.symm ∘ P := by
      filter_upwards [sc] with p hpc
      by_cases z : b p.1=0
      · simp [spinLevelChartShift,z,P,c.left_inv hpc,c]
      · simp [spinLevelChartShift,z,P,c]
    filter_upwards [sp,tar,eq.eventually_nhds] with p hp htar hEq
    exact ((smoothSurfaceChartInverse_at a htar).comp p hp).congr_of_eventuallyEq hEq
  · have away : ∀ᶠ p : Y × ℝ in 𝓝 (y,0),b p.1=0 := continuousAt_fst (notMem_tsupport_iff_eventuallyEq.mp ys)
    have eq : spinLevelChartShift F a b v =ᶠ[𝓝 (y,0)] F := away.mono (fun p z=>by simp [spinLevelChartShift,z])
    filter_upwards [sF y,eq.eventually_nhds] with p h e
    exact h.congr_of_eventuallyEq e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_level_chart_shift_smooth
