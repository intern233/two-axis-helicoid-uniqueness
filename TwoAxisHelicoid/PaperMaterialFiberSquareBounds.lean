import TwoAxisHelicoid.PaperMaterialTrialComponents
import TwoAxisHelicoid.PaperMaterialChartFiniteSupport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology ContDiff

/-- Value and directional derivative sums over all actual material
labels satisfy the scalar trial estimates without a cardinality factor. -/
theorem material_chart_fiber_square_bounds {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (D:G.Edge→ℤ) (χ:ι→ℂ→ℝ)
    (φ:ℂ→ℝ) (n:ℕ) (i:ι) (S:Finset ℤ) (wide:∀ s∈integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge),s∈S)
    (smooth:∀ i,ContDiff ℝ ∞ (χ i)) (sf:ContDiff ℝ ∞ φ) {z:ℂ}
    (pos:∀ i,0≤χ i z) (one:∑ i,χ i z=1) (zero:∀ e:ℂ,∑ i,fderiv ℝ (χ i) z e=0) :
    let μ:=Real.sqrt (2/((n:ℝ)+1))
    let t:=materialChartTrial G D χ (bufferedMaterialAmplitude n D) φ i
    |(∑ s∈S,(t s z)^2)-(φ z)^2| ≤ (|φ z| * μ)*(2*|φ z|+|φ z| * μ) ∧
    ∀ e:ℂ, let d:=fderiv ℝ φ z e
      let R:=(|d|+|φ z| * ∑ k,|fderiv ℝ (χ k) z e|)*μ
      |(∑ s∈S,(fderiv ℝ (t s) z e)^2)-d^2|≤R*(2*|d|+R) := by
  classical
  intro μ t
  let w:=bufferedMaterialAmplitude n D
  obtain ⟨T,a,v,_,coordinate,outside,unit,near⟩:=material_chart_amplitude_vectors G D n i
  have parts:=material_trial_components G D χ w φ i T v coordinate smooth sf z
  have err:=material_trial_value_and_direction χ v a μ φ (sf.differentiable (by simp) z)
    (fun i=>(smooth i).differentiable (by simp) z) unit near pos one zero
  have zeroS (s:ℤ) (off:s∉S):t s=0:=by
    have o:s∉integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge):=fun h=>off (wide s h)
    funext x
    change φ x*materialChartWeight G D χ w i s x=0
    rw [show materialChartWeight G D χ w i s=0 from material_chart_weight_off_window G D n χ i s o]
    simp
  have zeroT (s:ℤ) (off:s∉T):t s=0:=by
    funext x
    simp [t,materialChartTrial,materialChartWeight,(outside s off).2]
  have val: (∑ s∈S,(t s z)^2)=∑ s∈T,(t s z)^2:=finite_sum_same_material_support S T _
    (fun s off=>by simp [zeroS s off]) (fun s off=>by simp [zeroT s off])
  refine ⟨?_,?_⟩
  · rw [val,parts.1]
    exact err.1
  · intro e
    have diff: (∑ s∈S,(fderiv ℝ (t s) z e)^2)=∑ s∈T,(fderiv ℝ (t s) z e)^2:=
      finite_sum_same_material_support S T _ (fun s off=>by simp [zeroS s off]) (fun s off=>by simp [zeroT s off])
    rw [diff,parts.2 e]
    exact err.2 e

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_chart_fiber_square_bounds
