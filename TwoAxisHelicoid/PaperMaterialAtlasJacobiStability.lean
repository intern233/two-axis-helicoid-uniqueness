import TwoAxisHelicoid.PaperMaterialSecantChartBound
import TwoAxisHelicoid.PaperMaterialCompactEnergyLimit

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace MeasureTheory
open scoped NormalGraphNorms ContDiff Topology

/-- Arbitrarily accurate physical pairs on all finite material word windows
force stability of the fixed compact test. Monodromy of the charts is allowed;
every diagram can have completely different integer displacements. -/
theorem material_atlas_jacobi_stability {ι:Type} [Fintype ι] {o:ℂ} {Ω:Set ℂ}
    (G:MaterialDiskRoutes ι o Ω) [DecidableEq G.Edge] (ho:o∈Ω) (op:IsOpen Ω)
    (Y:ℂ→Fin 3→ℝ) (geom:∀ z∈Ω,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
         ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z))
    (χ:ι→ℂ→ℝ) (weights:∀ i,ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
         tsupport (χ i)⊆G.disk i ∧ ∀ z,0≤χ i z)
    (φ:ℂ→ℝ) (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆Ω)
    (partition:∀ z∈tsupport φ,(∑ i,χ i z)=1 ∧ ∀ e:ℂ,(∑ i,fderiv ℝ (χ i) z e)=0)
    (actual:∀ δ>0,∀ N:ℕ,∃ (D:G.Edge→ℤ) (H:ℂ→Set ℝ),Nonempty (MaterialWordCharts G N D H (fun i u=>
      ContDiffOn ℝ ∞ u (G.disk i) ∧ PhysicalSheetWeakAreaEquation Y u (G.disk i) ∧
      ∀ z∈G.disk i, |u z|+‖fderiv ℝ u z‖<δ))) :
    0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2 := by
  classical
  let P:=jacobiPotentialDensity Y
  let B:=fun z=>planeGradientSq φ z-P z*(φ z)^2
  have pc:=physical_jacobi_potential_continuous op Y geom
  have bi:=compact_log_base_jacobi_integrable op P φ pc sf cf sub
  obtain ⟨M,big,bounds⟩:=material_fixed_compact_bounds cf P φ χ (pc.mono sub) sf (fun i=>(weights i).1)
  let u:ℝ:=(2+M)*(8*M^4)
  let v:ℝ:=45*M^4
  have mp:0≤M:=zero_le_one.trans big
  have up:0≤u:=by dsimp [u]; positivity
  apply material_compact_energy_limit cf B bi (u+v)
  intro ε ep
  obtain ⟨δ,dp,est⟩:=material_atlas_secant_energy_nonnegative G ho op Y geom χ weights φ sf partition ep
  obtain ⟨n,small,tol⟩:=exists_material_rank_tolerance ep
  let μ:=Real.sqrt (2/((n:ℝ)+1))
  let N:=Fintype.card G.Edge*n+Fintype.card G.Edge+1
  have wide:Fintype.card G.Edge*n+Fintype.card G.Edge≤N:=Nat.le_succ _
  have np:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨D,H,⟨C⟩⟩:=actual δ dp N
  let S:Finset ℤ:=(integerWordWindow_finite D (N+1)).toFinset
  let w:=bufferedMaterialAmplitude n D
  let Q:=C.secantEnergy (physicalConformalFrame Y) χ w φ
  obtain ⟨qi,qp,near⟩:=est n N np wide D H C
  refine ⟨fun z=>∑ i,∑ s∈S,Q i s z,qi,qp,?_,?_⟩
  · intro z hz
    obtain ⟨pot,val,dx,dy,cx,cy⟩:=bounds z hz
    have un:=partition z hz
    have gz:=Filter.eventually_of_mem (op.mem_nhds (sub hz)) (fun w hw=>geom w hw)
    have row (i:ι):(∑ s∈S,Q i s z)≤χ i z*(B z+μ*u+ε*v):=
      C.secant_chart_upper Y χ φ n wide (fun k=>(weights k).1) sf i z (fun k=>(weights k).2.2.2 z)
        un.1 un.2 (weights i).2.2.1 gz big ep.le small pot val dx dy cx cy (near i · z)
    calc
      _ ≤ ∑ i,χ i z*(B z+μ*u+ε*v):=Finset.sum_le_sum (fun i _=>row i)
      _ = B z+μ*u+ε*v:=by rw [←Finset.sum_mul,un.1,one_mul]
      _ ≤ B z+ε*(u+v):=by linarith only [mul_le_mul_of_nonneg_right tol up, mul_add ε u v]
  · intro z off
    have trial (i:ι) (s:ℤ): graphHeightJet (materialChartTrial G D χ w φ i s) z=0:=by
      apply graphHeightJet_zero_off_support
      apply fun hm=>off (closure_mono (s:=Function.support (materialChartTrial G D χ w φ i s)) (t:=Function.support φ) ?_ hm)
      intro t nonzero zero
      exact nonzero (by simp [materialChartTrial,zero])
    have out (i:ι) (s:ℤ): Q i s z=0:=by simp [Q,MaterialWordCharts.secantEnergy,trial]
    simp [out,B,planeGradientSq,planePartial,image_eq_zero_of_notMem_tsupport off,fderiv_of_notMem_tsupport ℝ off]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_atlas_jacobi_stability
