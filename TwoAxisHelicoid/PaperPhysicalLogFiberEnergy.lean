import TwoAxisHelicoid.PaperPhysicalLogWeightCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

/-- The full fiber sum of squared derivatives of the lifted base test
satisfies the exact localization identity on the simultaneous logarithm cover. -/
theorem actualLogFiber_localization {ι:Type} [Fintype ι] (p:ι→ℂ) (o:ℂ) (away:∀i,o≠p i)
    (n:ℕ) [NeZero n] {γ:ℝ→ℂ} {t:ℝ} {V:ℂ} (dγ:HasDerivAt γ V t) (center:γ t=o)
    {φ:ℝ→ℝ} {a:ℝ} (dφ:HasDerivAt φ a t) :
    ∑' w:punctureLogFiber p o,(deriv (fun s=>φ s*localLogWeight p o n w (γ s)) t)^2=
      a^2+(φ t)^2*∑' w:punctureLogFiber p o,(deriv (fun s=>localLogWeight p o n w (γ s)) t)^2 := by
  let w:punctureLogFiber p o:=⟨fun i=>Complex.log (o-p i),fun i=>Complex.exp_log (sub_ne_zero.mpr (away i))⟩
  let E: (ι→ℤ)≃punctureLogFiber p o:=Equiv.ofBijective _ (punctureLogShift_bijective p o w)
  let q:=fun s i=>localLogAngle p o w i (γ s)
  have h:=deckTensorWeight_localization n (q:=q) (fun i=>localLogAngle_physical_deriv p o w i dγ center) dφ
  rw [←E.tsum_eq (fun u=>(deriv (fun s=>φ s*localLogWeight p o n u (γ s)) t)^2),
    ←E.tsum_eq (fun u=>(deriv (fun s=>localLogWeight p o n u (γ s)) t)^2)]
  have eq (k:ι→ℤ) (s:ℝ):localLogWeight p o n (E k) (γ s)=deckTensorWeight n (q s) k:=
    localLogWeight_shift p o n w k (γ s)
  simpa only [eq] using h

theorem actualLogFiber_directional_dirichlet : ∃ C:ℝ,0≤C ∧
    ∀ {ι:Type} [Fintype ι] (p:ι→ℂ) (o:ℂ) (_away:∀i,o≠p i) (n:ℕ) [NeZero n]
      {γ:ℝ→ℂ} {t:ℝ} {V:ℂ},HasDerivAt γ V t → γ t=o →
      ∑' w:punctureLogFiber p o,(deriv (fun s=>localLogWeight p o n w (γ s)) t)^2 ≤
        (Fintype.card ι:ℝ)*(C/(n:ℝ)^2)*(∑ i,((V/(o-p i)).im/(2*Real.pi))^2) := by
  obtain ⟨C,C0,bound⟩:=deckTensor_directional_dirichlet
  refine ⟨C,C0,?_⟩
  intro ι fi p o away n nn γ t V dγ center
  let w:punctureLogFiber p o:=⟨fun i=>Complex.log (o-p i),fun i=>Complex.exp_log (sub_ne_zero.mpr (away i))⟩
  let E: (ι→ℤ)≃punctureLogFiber p o:=Equiv.ofBijective _ (punctureLogShift_bijective p o w)
  let q:=fun s i=>localLogAngle p o w i (γ s)
  have H:=bound n (q:=q) (fun i=>localLogAngle_physical_deriv p o w i dγ center)
  rw [←E.tsum_eq (fun u=>(deriv (fun s=>localLogWeight p o n u (γ s)) t)^2)]
  have eq (k:ι→ℤ) (s:ℝ):localLogWeight p o n (E k) (γ s)=deckTensorWeight n (q s) k:=
    localLogWeight_shift p o n w k (γ s)
  simpa only [eq] using H

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actualLogFiber_localization
#print axioms TwoAxisHelicoid.Paper.actualLogFiber_directional_dirichlet
