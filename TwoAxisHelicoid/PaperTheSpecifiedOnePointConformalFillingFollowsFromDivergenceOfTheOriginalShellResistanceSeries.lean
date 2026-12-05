import TwoAxisHelicoid.PaperEveryOriginalIdealArcHasFiniteTotalInverseAreaDensityOnDisjointDistantShells
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology MeasureTheory
open scoped Manifold ContDiff ENNReal

/-- Divergence of the sum of squared shell widths divided by original
surface areas on arbitrarily distant disjoint shells forces the prescribed
one-point analytic filling, without an axis or a blowdown assumption. -/
theorem paper_construction_2_9_part_2_of_divergent_original_shell_resistances
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (shell:∀H>0,∃r R:ℕ→ℝ,(∀i,H≤r i ∧ r i<R i) ∧
      (Pairwise fun i j=>Disjoint (Icc (r i) (R i)) (Icc (r j) (R j))) ∧
      (∑'i,(ENNReal.ofReal (R i-r i))^2/s.physicalRiemannianArea
        {q|‖coordinateToEuclidean (s.position q)‖∈Icc (r i) (R i)})=⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨j,_,d,r,_,rp,_,_,_,_,_,arc⟩:=
    raw_no_conformal_fill_forces_summable_inverse_original_shell_densities_on_every_ideal_arc s hs normal hS no
  have realNorm:‖(r:ℂ)‖=r:=by simp [Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨H,hp,bound⟩:=arc (r:ℂ) realNorm univ univ_mem
  obtain ⟨lo,hi,size,dis,sum⟩:=shell H hp
  have small:=bound lo hi size dis
  apply small.not_ge
  rw [←sum]
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.div_le_div_left
  exact measure_mono fun _ h=>h.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_divergent_original_shell_resistances
