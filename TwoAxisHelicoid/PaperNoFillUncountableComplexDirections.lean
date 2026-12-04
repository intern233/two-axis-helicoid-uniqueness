import TwoAxisHelicoid.PaperCountableProjectiveDirections
import TwoAxisHelicoid.PaperNonfillMeetsEveryComplexHyperplane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function
open scoped Topology Manifold ContDiff

/-- Noncompactifiability forces uncountably many genuine complex
projective directions of the three physical end primitives. Given ANY
countable list of complex lines, the actual witnessing escaping sequence
also has a finite limit for a scalar projection with coefficients (1,t,t²). -/
theorem raw_no_conformal_fill_escapes_any_countable_projective_list {M:Set E3}
    (hM:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) :
    letI:=S
    ∃K:Set M,IsCompact K ∧ ∃Z:M→Fin 3→ℂ,(∀p k,(Z p k).re=p.val k) ∧
      (∀k,∀p∉K,ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ) ω (fun q=>Z q k) p) ∧
      ∀C:Set (Fin 3→ℂ),C.Countable → ∃u:ℕ→M,∃v:Fin 3→ℂ,∃t:ℝ,∃b:ℂ,
        ‖v‖=1 ∧ (∀w∈C,∀c:ℂ,v≠c • w) ∧ (∑k,((t:ℂ)^k.val)*v k)=0 ∧
        Tendsto (fun n=>‖(u n).val‖) atTop atTop ∧ Tendsto (fun n=>∑k,((t:ℂ)^k.val)*Z (u n) k) atTop (𝓝 b) ∧
        Tendsto (fun n=>‖Z (u n)‖⁻¹ • Z (u n)) atTop (𝓝 v) := by
  let _:=S
  obtain ⟨K,ck,Z,real,forms,hits⟩:=raw_no_conformal_fill_meets_every_complex_hyperplane hM normal hS no
  refine ⟨K,ck,Z,real,fun k p hp=>(forms k p hp).1,?_⟩
  intro C cc
  obtain ⟨t,avoid⟩:=complex_hyperplane_avoids_countable_lines (C:=C \ {0}) (cc.mono sdiff_subset)
    (fun _ hw=>hw.2)
  obtain ⟨u,b,v,norm,ker,phys,scalar,dir⟩:=hits (fun k=>(t:ℂ)^k.val)
  refine ⟨u,v,t,b,norm,?_,ker,phys,scalar,dir⟩
  have vn:v≠0:=fun h=>by simp [h] at norm
  intro w hw c eq
  have nn:c≠0:=fun h=>vn (by simpa [h] using eq)
  have wn:w≠0:=fun h=>vn (by simpa [h] using eq)
  have z:c*(∑k,((t:ℂ)^k.val)*w k)=0:=by
    rw [eq] at ker
    simpa only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm] using ker
  exact avoid w ⟨hw,wn⟩ ((mul_eq_zero.mp z).resolve_left nn)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_no_conformal_fill_escapes_any_countable_projective_list

