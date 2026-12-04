import TwoAxisHelicoid.PaperMaterialFiberEnergyEstimate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped NormalGraphNorms ContDiff

/-- Compare the sum on one chart using the actual entries of its weak-graph
diagram. The compactly supported partition weight annihilates all entries
outside the chart. -/
theorem MaterialWordCharts.secant_chart_upper {ι:Type*} [Fintype ι] {o:ℂ} {Ω:Set ℂ}
    {G:MaterialDiskRoutes ι o Ω} [DecidableEq G.Edge] {N:ℕ} {D:G.Edge→ℤ}
    {H:ℂ→Set ℝ} {P:ι→(ℂ→ℝ)→Prop} (C:MaterialWordCharts G N D H P)
    (Y:ℂ→Fin 3→ℝ) (χ:ι→ℂ→ℝ) (φ:ℂ→ℝ) (n:ℕ) (wide:Fintype.card G.Edge*n+Fintype.card G.Edge≤N)
    (smooth:∀ i,ContDiff ℝ ∞ (χ i)) (sf:ContDiff ℝ ∞ φ) (i:ι) (z:ℂ)
    (pos:∀ i,0≤χ i z) (one:∑ i,χ i z=1) (zero:∀ e:ℂ,∑ i,fderiv ℝ (χ i) z e=0)
    (supp:tsupport (χ i)⊆G.disk i)
    (geom:∀ᶠ w in 𝓝 z,(∀ k,HarmonicAt (fun u=>Y u k) w) ∧ ConformalCoordinateDerivatives Y w ∧ Injective (fderiv ℝ Y w))
    {M ε:ℝ} (big:1≤M) (ep:0≤ε) (tiny:Real.sqrt (2/((n:ℝ)+1))≤1)
    (pot:|jacobiPotentialDensity Y z|≤M) (value:|φ z|≤M)
    (dx:|fderiv ℝ φ z 1|≤M) (dy:|fderiv ℝ φ z I|≤M)
    (cx:(∑ k,|fderiv ℝ (χ k) z 1|)≤M) (cy:(∑ k,|fderiv ℝ (χ k) z I|)≤M)
    (near:∀ s:integerWordWindow D (N+1), z∈G.disk i →
       ‖physicalSecantOn (physicalConformalFrame Y) (C.lower s i) (C.upper s i) z-
         heightAreaFamilyHessian (physicalConformalFrame Y z) 0‖≤ε) :
    let μ:=Real.sqrt (2/((n:ℝ)+1))
    let S:Finset ℤ:=(integerWordWindow_finite D (N+1)).toFinset
    (∑ s∈S,C.secantEnergy (physicalConformalFrame Y) χ (bufferedMaterialAmplitude n D) φ i s z) ≤
      χ i z*(planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2+
             μ*((2+M)*(8*M^4))+ε*(45*M^4)) := by
  classical
  intro μ S
  let w:=bufferedMaterialAmplitude n D
  let T:=materialChartTrial G D χ w φ i
  let V:=jacobiPotentialDensity Y z
  let L:=fun s=>planeGradientSq (T s) z-V*(T s z)^2
  have inWindow {s:ℤ} (hs:s∈S):s∈integerWordWindow D (N+1):=by simpa [S] using hs
  by_cases inside:z∈G.disk i
  · have full:∀ s∈integerWordWindow D (Fintype.card G.Edge*n+Fintype.card G.Edge),s∈S:=by
      intro s hs
      simpa [S] using integerWordWindow_mono D (Nat.le_succ_of_le wide) hs
    have bounds:=uniform_material_fiber_square_error G D χ φ n i S full smooth sf pos one zero big value tiny
    have ⟨jbound,base⟩:=material_fiber_energy_estimates T φ z big tiny pot value dx dy bounds.1
      (bounds.2 1 dx cx) (bounds.2 I dy cy)
    have point (s:ℤ) (hs:s∈S):
        C.secantEnergy (physicalConformalFrame Y) χ w φ i s z ≤ χ i z*(L s+ε*‖graphHeightJet (T s) z‖^2):=by
      let h:=inWindow hs
      let A:=physicalSecantOn (physicalConformalFrame Y) (C.lower ⟨s,h⟩ i) (C.upper ⟨s,h⟩ i) z
      let B:=heightAreaFamilyHessian (physicalConformalFrame Y z) 0
      let v:=graphHeightJet (T s) z
      have diff:=((abs_le.mp (graph_hessian_op_error A B v)).2).trans
        (mul_le_mul_of_nonneg_right (near ⟨s,h⟩ inside) (sq_nonneg _))
      have eq:B v v=L s:=physical_jacobi_density_eq_jet_hessian geom (T s)
      have hcomp:A v v≤L s+ε*‖v‖^2:=by linarith
      simpa only [MaterialWordCharts.secantEnergy,dite_eq_left h] using mul_le_mul_of_nonneg_left hcomp (pos i)
    calc
      _ ≤ ∑ s∈S,χ i z*(L s+ε*‖graphHeightJet (T s) z‖^2):=Finset.sum_le_sum point
      _ = χ i z*((∑ s∈S,L s)+ε*∑ s∈S,‖graphHeightJet (T s) z‖^2):=by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ _ :=mul_le_mul_of_nonneg_left (add_le_add base (mul_le_mul_of_nonneg_left jbound ep)) (pos i)
  · have hχ:χ i z=0:=image_eq_zero_of_notMem_tsupport (fun h=>inside (supp h))
    simp [MaterialWordCharts.secantEnergy,hχ]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.MaterialWordCharts.secant_chart_upper
