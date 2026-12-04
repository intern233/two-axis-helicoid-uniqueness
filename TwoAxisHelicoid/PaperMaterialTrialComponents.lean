import TwoAxisHelicoid.PaperMaterialAtlasEnergy
import TwoAxisHelicoid.PaperMaterialTrialJetError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology ContDiff

/-- The Hilbert norm is the sum of squares of the actual scalar trials,
and the same statement holds for their differentiated first jets. -/
theorem material_trial_components {ι : Type*} [Fintype ι] {o : ℂ} {Ω : Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) (D:G.Edge→ℤ) (χ:ι→ℂ→ℝ) (w:ℤ→ℝ) (φ:ℂ→ℝ)
    (i:ι) (T:Finset ℤ) (v:ι→EuclideanSpace ℝ T)
    (coordinate:∀ k (s:T),v k s=w (s+G.displacement D i k))
    (smooth:∀ k,ContDiff ℝ ∞ (χ k)) (sf:ContDiff ℝ ∞ φ) :
    let U:=fun x=>∑ k,χ k x • v k
    let Ψ:=fun x=>φ x • U x
    ∀ z:ℂ, (∑ s∈T,(materialChartTrial G D χ w φ i s z)^2)=‖Ψ z‖^2 ∧
      ∀ e:ℂ,(∑ s∈T,(fderiv ℝ (materialChartTrial G D χ w φ i s) z e)^2)=‖fderiv ℝ Ψ z e‖^2 := by
  intro U Ψ
  let ev (s:T):EuclideanSpace ℝ T→L[ℝ]ℝ:=PiLp.proj 2 (fun _:T=>ℝ) s
  have relations (s:T):materialChartTrial G D χ w φ i s=(ev s) ∘ Ψ:=by
    funext z
    change _=(ev s) (φ z • ∑ k,χ k z • v k)
    rw [map_smul,map_sum]
    simp only [map_smul,smul_eq_mul]
    change _=φ z*∑ k,χ k z*(v k s)
    simp only [coordinate]
    rfl
  have dU (z:ℂ):DifferentiableAt ℝ U z:=
    (HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun k _=>((smooth k).differentiable (by simp) z).hasFDerivAt.smul_const (v k))).differentiableAt
  have dΨ (z:ℂ):DifferentiableAt ℝ Ψ z:= (sf.differentiable (by simp) z).smul (dU z)
  intro z
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq]
    rw [←Finset.sum_attach T (fun s:ℤ=>(materialChartTrial G D χ w φ i s z)^2)]
    apply Finset.sum_congr rfl
    intro s _
    rw [relations s]
    rfl
  · intro e
    rw [EuclideanSpace.real_norm_sq_eq,←Finset.sum_attach T (fun s:ℤ=>(fderiv ℝ (materialChartTrial G D χ w φ i s) z e)^2)]
    apply Finset.sum_congr rfl
    intro s _
    rw [relations s,((ev s).hasFDerivAt.comp z (dΨ z).hasFDerivAt).fderiv]
    rfl

theorem finite_sum_same_material_support (S T:Finset ℤ) (f:ℤ→ℝ)
    (offS:∀ s∉S,f s=0) (offT:∀ s∉T,f s=0) : ∑ s∈S,f s=∑ s∈T,f s :=
  by
  calc
    _ = ∑' s:ℤ, f s := (tsum_eq_sum offS).symm
    _ = _ := tsum_eq_sum offT

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_trial_components
#print axioms TwoAxisHelicoid.Paper.finite_sum_same_material_support
