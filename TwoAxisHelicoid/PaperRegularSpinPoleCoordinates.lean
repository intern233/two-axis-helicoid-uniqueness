import TwoAxisHelicoid.PaperSpinPrincipalObstruction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

/-- Clearing a pole by z^n shifts, without rescaling, the normalized Taylor
coefficients. This identifies the abstract regular jet with actual Taylor data. -/
theorem spinTaylorCoefficient_mul_power (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (n i : ℕ) :
    spinTaylorCoefficient (fun z=>z^n*g z) (n+i) = spinTaylorCoefficient g i := by
  have power : AnalyticAt ℂ (fun z : ℂ=>z^n) 0 := analyticAt_id.pow n
  have expansion := iteratedDeriv_mul (n:=n+i) power.contDiffAt hg.contDiffAt
  unfold spinTaylorCoefficient
  change iteratedDeriv (n+i) ((fun z : ℂ=>z^n)*g) 0 / _ = _
  rw [expansion,Finset.sum_eq_single n]
  · rw [iteratedDeriv_fun_pow_zero,ite_eq_left rfl]
    simp only [Nat.add_sub_cancel_left]
    have cnt : ((n+i).choose n : ℂ) * (n.factorial:ℂ) * (i.factorial:ℂ) = ((n+i).factorial:ℂ) := by
      exact_mod_cast (show (n+i).choose n * n.factorial * i.factorial=(n+i).factorial by
        simpa using (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n i)))
    have dn : ((n+i).factorial:ℂ) ≠ 0 := by exact_mod_cast (n+i).factorial_ne_zero
    have di : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    field_simp [dn,di]
    linear_combination iteratedDeriv i g 0 * cnt
  · intro j _ jn
    rw [iteratedDeriv_fun_pow_zero,ite_eq_right jn,Nat.cast_zero,mul_zero,zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

/-- Actual regular Taylor coordinates of a member of the removable-pole subspace. -/
theorem boundedSpin_regular_coordinates_of_germ
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (s : boundedPoleSpinSections E μ A p d u n) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (rep : ∀ᶠ z in 𝓝[≠] (0:ℂ),s.val (d.symm z) = g z • u (d.symm z)) :
    ∀ i : Fin n,(boundedSpinPoleJetLinear E μ A p d u n nonzero s).1 i = spinTaylorCoefficient g i.val := by
  let f := boundedSpinNumerator E μ A p d u n s
  have eq : f =ᶠ[𝓝 (0:ℂ)] fun z=>z^n*g z := by
    apply boundedSpinNumerator_germ E μ A p d u n nonzero s _ ((analyticAt_id.pow n).mul hg)
    filter_upwards [rep,self_mem_nhdsWithin] with z rz zn
    change s.val (d.symm z) = (z^n*g z/z^n) • u (d.symm z)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n zn)]
    exact rz
  intro i
  change spinTaylorCoefficient f (n+i.val) = _
  rw [← spinTaylorCoefficient_mul_power g hg n i.val]
  exact congrArg (fun a : ℂ=>a/((n+i.val).factorial:ℂ)) (eq.iteratedDeriv_eq (n+i.val))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTaylorCoefficient_mul_power
#print axioms TwoAxisHelicoid.Paper.boundedSpin_regular_coordinates_of_germ
