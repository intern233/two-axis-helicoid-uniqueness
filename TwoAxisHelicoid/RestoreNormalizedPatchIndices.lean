import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.UniformConvergence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function
open scoped Topology ContDiff

/-- Locally uniform limits pull back along a convergent map of indices. -/
theorem locally_uniform_on_index_pullback {ι κ D E:Type*}
    [TopologicalSpace D] [UniformSpace E] {f:ι → D → E} {F:D → E}
    {l:Filter ι} {k:Filter κ} {σ:κ → ι} {U:Set D}
    (limit:TendstoLocallyUniformlyOn f F l U) (indices:Tendsto σ k l) :
    TendstoLocallyUniformlyOn (fun n => f (σ n)) F k U := by
  intro V hV z hz
  obtain ⟨W,near,eventual⟩ := limit V hV z hz
  exact ⟨W,near,indices.eventually eventual⟩

/-- Restore original sequence indices and original physical scale after
normalizing a finite tail of actual surface patches. Bad initial indices
use constant maps; they disappear in every filter finer than `atTop`.
Both positions and their actual derivatives converge along the original
common filter. -/
theorem restore_normalized_patch_indices {M D E:Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X:M → E) (a:ℕ → ℝ) (p:ℕ → M) (N:ℕ) {μ:ℝ} (μne:μ≠0)
    (φ:ℕ → D → M) {F:D → E} {U:Set D} {l:Filter ℕ} (finer:l≤atTop) {c:E}
    (center:Tendsto (fun n => a n•X (p n)) l (𝓝 c))
    (df:∀ z∈U,DifferentiableAt ℝ F z)
    (diff:∀ n z,z∈U → DifferentiableAt ℝ
      (fun z => (μ*a (n+N))•(X (φ n z)-X (p (n+N)))) z)
    (limit:TendstoLocallyUniformlyOn
      (fun n z => (μ*a (n+N))•(X (φ n z)-X (p (n+N)))) F
      (Filter.map (fun n => n-N) l) U)
    (dlimit:TendstoLocallyUniformlyOn
      (fun n => fderiv ℝ (fun z => (μ*a (n+N))•(X (φ n z)-X (p (n+N)))))
      (fderiv ℝ F) (Filter.map (fun n => n-N) l) U) :
    ∃ ψ:ℕ → D → M,
      (∀ n z,z∈U → DifferentiableAt ℝ (fun z => a n•X (ψ n z)) z) ∧
      TendstoLocallyUniformlyOn (fun n z => a n•X (ψ n z)) (fun z => c+μ⁻¹•F z) l U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fun z => a n•X (ψ n z)))
        (fderiv ℝ (fun z => c+μ⁻¹•F z)) l U := by
  let Z := fun n (z:D) => (μ*a (n+N))•(X (φ n z)-X (p (n+N)))
  let ψ := fun n => if N≤n then φ (n-N) else fun _ => p 0
  have good : ∀ᶠ n in l,N≤n := finer (eventually_ge_atTop N)
  have same (n:ℕ) (hn:N≤n) :
      (fun z => a n•X (ψ n z))=(fun z => a n•X (p n)+μ⁻¹•Z (n-N) z) := by
    funext z
    simp only [ψ,ite_eq_left hn,Z,Nat.sub_add_cancel hn,smul_smul]
    rw [← mul_assoc,inv_mul_cancel₀ μne,one_mul,smul_sub]
    abel
  have derivative (n:ℕ) (hn:N≤n) (z:D) (hz:z∈U) :
      fderiv ℝ (fun z => a n•X (ψ n z)) z=μ⁻¹•fderiv ℝ (Z (n-N)) z := by
    rw [same n hn]
    exact (((diff (n-N) z hz).hasFDerivAt.const_smul μ⁻¹).const_add (a n•X (p n))).fderiv
  have scaled := locally_uniform_on_index_pullback limit (Filter.tendsto_map)
  have dscaled := locally_uniform_on_index_pullback dlimit (Filter.tendsto_map)
  let L : E→L[ℝ] E := μ⁻¹•ContinuousLinearMap.id ℝ E
  let A : (D→L[ℝ] E) →L[ℝ] (D→L[ℝ] E) := μ⁻¹•ContinuousLinearMap.id ℝ (D→L[ℝ] E)
  have normlimit := L.uniformContinuous.comp_tendstoLocallyUniformlyOn scaled
  have physical := (center.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn.add normlimit
  have dphysical := A.uniformContinuous.comp_tendstoLocallyUniformlyOn dscaled
  refine ⟨ψ,?_,?_,?_⟩
  · intro n z hz
    by_cases hn:N≤n
    · rw [same n hn]
      exact (differentiableAt_const _).add ((diff (n-N) z hz).const_smul μ⁻¹)
    · simp only [ψ,ite_eq_right hn]
      exact differentiableAt_const _
  · apply physical.congr_inseparable
    filter_upwards [good] with n hn
    intro z _
    exact Inseparable.of_eq ((congrFun (same n hn) z).symm)
  · apply (dphysical.congr_inseparable ?_).congr_right
    · intro z hz
      exact (((df z hz).hasFDerivAt.const_smul μ⁻¹).const_add c).fderiv.symm
    · filter_upwards [good] with n hn
      intro z hz
      exact Inseparable.of_eq (derivative n hn z hz).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.locally_uniform_on_index_pullback
#print axioms TwoAxisHelicoid.restore_normalized_patch_indices
