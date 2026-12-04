import TwoAxisHelicoid.PaperSpinMarkedRegularDifferential

set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint ContDiff Manifold

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

/-- Converts a punctured-coordinate computation into a germ identity
of the actual cotangent sections on the compact surface. -/
theorem differential_near_parameter (D : Finset ℂ) (p : B.Curve) (d : OpenPartialHomeomorph B.Curve ℂ)
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω B.Curve) (hp : p∈d.source) (h0 : d p=0)
    (param : ℂ → ℂ × ℂ) (k : ℤ) (u : ℂ→ℂ)
    (inv : ∀ w≠0,B.xy (d.symm w)=param w)
    (hol : ∀ w≠0,DifferentiableAt ℂ (fun v=>(param v).1) w)
    (expansion : ∀ᶠ w in 𝓝[≠] (0:ℂ),spinCanonicalPullback D param w=(w^k)^2*u w) :
    ∀ᶠ z in 𝓝[≠] p,B.differential D z=((d z)^k)^2 • spinWeightedDifferential (u ∘ d) d z := by
  have d0 : Tendsto d (𝓝[≠] p) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0 ▸ (d.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hp)] with z ne hz
    exact fun van=>ne (d.injOn hz hp (van.trans h0.symm))
  filter_upwards [d0.eventually expansion,d0.eventually self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hp)] with z he nz hz
  have agree : ∀ᶠ x in 𝓝 z,B.xy x=param (d x) := by
    filter_upwards [d.open_source.mem_nhds hz,(d.continuousAt hz).eventually_ne nz] with x hx nx
    exact (congrArg B.xy (d.left_inv hx).symm).trans (inv _ nx)
  rw [B.differential_in_parameter hd hz param (hol _ nz) agree,he,spinWeightedDifferential]
  exact (smul_smul _ _ (show SurfaceCanonicalFiber z from mfderiv 𝓘(ℂ) 𝓘(ℂ) d z)).symm

def finiteParameter (e : B.S) := B.finiteChart (spinAffineRamifiedChart B.S e e.property)
def finiteMultiplicity (D : Finset ℂ) (e : B.S) : ℤ := if (e:ℂ)∈D then 1 else 0

theorem finite_expansion (D : Finset ℂ) (e : B.S) :
    ∀ᶠ z in 𝓝[≠] (B.finiteMark e),B.differential D z=((B.finiteParameter e z)^B.finiteMultiplicity D e)^2 •
      spinWeightedDifferential ((spinCanonicalRamifiedUnit B.S D e) ∘ B.finiteParameter e) (B.finiteParameter e) z := by
  have src : B.finiteMark e∈(B.finiteParameter e).source :=
    (finiteOnePointChart_coe_source _ _).mpr ⟨(spinBranchRamificationUnit_properties B.S e).1,(spinBranchRamificationUnit_properties B.S e).2.1⟩
  have zero : B.finiteParameter e (B.finiteMark e)=0 := by
    change (0:ℂ)/_=0
    exact zero_div _
  apply B.differential_near_parameter D _ _ (B.finiteChart_maximal _) src zero
    (spinBranchRamificationParam B.S e) _ _ (fun _ _=>rfl)
    (fun _ _=>by change DifferentiableAt ℂ (fun w : ℂ=>(e:ℂ)+w^2) _; fun_prop)
  filter_upwards [spinCanonicalPullback_at_branch B.S D e] with w hw
  by_cases h : (e:ℂ)∈D <;> simpa [finiteMultiplicity,h] using hw

def infinityMultiplicity (D : Finset ℂ) : ℤ := (B.g:ℤ)-(D.card+1 : ℕ)

theorem infinity_expansion (D : Finset ℂ) :
    ∀ᶠ z in 𝓝[≠] B.infinity,B.differential D z=((B.atInfinity z)^B.infinityMultiplicity D)^2 •
      spinWeightedDifferential ((spinCanonicalInfinityUnit B.S D) ∘ B.atInfinity) B.atInfinity z := by
  apply B.differential_near_parameter D _ _ B.infinityChart_maximal OnePoint.infty_notMem_image_coe rfl
    (spinBranchInfinityParam B.S B.g) _ _ (fun _ nz=>B.infinity_inverse nz)
    (fun w nz=>by change DifferentiableAt ℂ (fun z : ℂ=>(z^2)⁻¹) w; fun_prop (disch:=exact pow_ne_zero _ nz))
  filter_upwards [spinCanonicalPullback_at_infinity B.S D B.g,self_mem_nhdsWithin] with w he nw
  change w≠0 at nw
  rw [infinityMultiplicity,zpow_sub₀ nw,zpow_natCast,zpow_natCast,div_pow]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero 2 (pow_ne_zero _ nw))).mpr
  simpa only [←pow_mul,Nat.mul_comm] using he

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.differential_near_parameter
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.finite_expansion
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.infinity_expansion
