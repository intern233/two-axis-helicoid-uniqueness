import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Uniform convergence of products from an actual normal majorant

The proof expands each finite product over its powerset and uses the actual
cofinal powerset net. Thus the uniform limit is the standard `tprod`, not
an independently introduced analytic product.
-/

namespace TwoAxisHelicoid
open Set Filter
open scoped Topology

/-- Normal summability of fᵢ-1 implies uniform convergence of the actual finite
products on the entire stated domain. -/
theorem normally_convergent_complex_product {ι X : Type*} {U : Set X}
    (f : ι → X → ℂ) (u : ι → ℝ) (hu : Summable u) (hu0 : ∀ i,0≤u i)
    (bound : ∀ i x, x∈U → ‖f i x‖≤u i) :
    TendstoUniformlyOn (fun s : Finset ι => fun x => ∏ i ∈ s, (1+f i x))
      (fun x => ∏' i, (1+f i x)) atTop U := by
  classical
  have hs := summable_finsetProd_of_summable_nonneg hu0 hu
  have hb (s : Finset ι) (x : X) (hx : x∈U) :
      ‖∏ i ∈ s, f i x‖≤∏ i ∈ s, u i :=
    (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) (fun i _ => bound i x hx))
  have hc := tendstoUniformlyOn_tsum hs hb
  have hp : TendstoUniformlyOn
      (fun s : Finset ι => fun x => ∑ q ∈ s.powerset, ∏ i ∈ q, f i x)
      (fun x => ∑' q : Finset ι, ∏ i ∈ q, f i x) atTop U :=
    fun V hV => tendsto_finset_powerset_atTop_atTop.eventually (hc V hV)
  have he : TendstoUniformlyOn (fun s : Finset ι => fun x => ∏ i ∈ s, (1+f i x))
      (fun x => ∑' q : Finset ι, ∏ i ∈ q, f i x) atTop U := by
    simpa only [Finset.prod_one_add] using! hp
  apply he.congr_right
  intro x hx
  have hn : Summable (fun i => ‖f i x‖) := hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bound i x hx)
  exact (tprod_one_add (summable_finsetProd_of_summable_norm hn)).symm

/-- A normally convergent product of holomorphic factors is holomorphic. -/
theorem normally_convergent_complex_product_differentiableOn {ι : Type*} {U : Set ℂ}
    (f : ι → ℂ → ℂ) (u : ι → ℝ) (hu : Summable u) (hu0 : ∀ i,0≤u i)
    (bound : ∀ i z, z∈U → ‖f i z‖≤u i)
    (hU : IsOpen U) (hf : ∀ i,DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∏' i, (1+f i z)) U := by
  have hprod (s : Finset ι) : DifferentiableOn ℂ
      (fun z => ∏ i ∈ s,(1+f i z)) U := by
    apply DifferentiableOn.fun_finsetProd
    intro i hi
    exact (differentiableOn_const (1:ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) U).add (hf i)
  exact (normally_convergent_complex_product f u hu hu0 bound).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall hprod) hU


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normally_convergent_complex_product
#print axioms TwoAxisHelicoid.normally_convergent_complex_product_differentiableOn
