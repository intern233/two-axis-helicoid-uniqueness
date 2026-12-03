import TwoAxisHelicoid.CM1PushoffLoopCore
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open scoped Topology ContDiff RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- An open topological disk on the actual embedded minimal surface contains
a smooth closed regular disk enclosing the given compact set in its interior.
Both its normal and parametrization have smooth global extensions. -/
theorem minimal_disk_regular_closed_subdisk {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (emb : Injective Y)
    (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p))
    (minim : ∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) {K : Set M} (compact : IsCompact K) (sub : K ⊆ V) :
    ∃ φ n : ℂ → E3, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧ InjOn φ (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ φ z) ∧
        (∀ v,⟪n z,fderiv ℝ φ z v⟫=0) ∧
        ∃ m∈(V:Set M), φ z=coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      ∀ k∈K, ∃ z∈ball (0:ℂ) 1, φ z=coordinateToEuclidean (Y k) := by
  obtain ⟨W,F,Ψ,N,hKW,hWV,dΨ,dN,iΨ,_,point⟩ :=
    cm1_green_disk_harmonic_conformal_chart emb reg minim T compact sub
  let J := (Subtype.val : W → M) ⁻¹' K
  have JC : IsCompact J :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKW)).mpr compact
  let A : Set ℂ := (fun w : W => (F w).val) '' J
  have AC : IsCompact A := JC.image (continuous_subtype_val.comp F.continuous)
  have Asub : A ⊆ ball (0:ℂ) 1 := by rintro _ ⟨x,_,rfl⟩; exact (F x).2
  obtain ⟨s,hs,hsA⟩ := exists_lt_subset_ball AC.isClosed Asub
  let σ := (1+max s 0)/2
  have pos : 0<σ := by dsimp [σ]; linarith [le_max_right s 0]
  have lt1 : σ<1 := by dsimp [σ]; linarith [max_lt hs (by norm_num : (0:ℝ)<1)]
  have small : s<σ := by dsimp [σ]; linarith [le_max_left s 0,max_lt hs (by norm_num : (0:ℝ)<1)]
  have ne : (σ:ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  have ns : ‖(σ:ℂ)‖=σ := by rw [norm_real,Real.norm_of_nonneg pos.le]
  let L : ℂ →L[ℝ] ℂ := (σ:ℝ) • ContinuousLinearMap.id ℝ ℂ
  have Lapp (z : ℂ) : L z=(σ:ℂ)*z := by simp [L,Complex.real_smul]
  have Linj : Injective L := by
    intro a b hab
    rw [Lapp,Lapp] at hab
    exact mul_left_cancel₀ ne hab
  let U := L ⁻¹' ball (0:ℂ) 1
  have op : IsOpen U := isOpen_ball.preimage L.continuous
  have incl : closedBall (0:ℂ) 1 ⊆ U := by
    intro z hz
    change L z ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff,Lapp,norm_mul,ns]
    exact (mul_le_of_le_one_right pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt lt1
  let P : ℂ → E3 := coordinateToEuclidean ∘ Ψ ∘ L
  let N' : ℂ → E3 := N ∘ L
  have smoothP : ContDiffOn ℝ ∞ P U :=
    coordinateToEuclidean.contDiff.comp_contDiffOn (dΨ.comp L.contDiff.contDiffOn (fun _ hz => hz))
  have smoothN : ContDiffOn ℝ ∞ N' U := dN.comp L.contDiff.contDiffOn (fun _ hz => hz)
  obtain ⟨χ,dχ,one,ssupp,_⟩ := DifferentialGeometry.Analysis.exists_bump_one_on
    (isCompact_closedBall (0:ℂ) 1) op incl
  let φ : ℂ → E3 := fun z => χ z • P z
  let n : ℂ → E3 := fun z => χ z • N' z
  have dφ : ContDiff ℝ ∞ φ := DifferentialGeometry.Analysis.contDiff_cutoff_smul op dχ ssupp smoothP
  have dn : ContDiff ℝ ∞ n := DifferentialGeometry.Analysis.contDiff_cutoff_smul op dχ ssupp smoothN
  have eqP (z) (hz : z∈closedBall (0:ℂ) 1) : φ z=P z := by simp [φ,one hz]
  have eqN (z) (hz : z∈closedBall (0:ℂ) 1) : n z=N' z := by simp [n,one hz]
  have fd (z) (hz : z∈closedBall (0:ℂ) 1) :
      fderiv ℝ φ z=coordinateToEuclidean.comp ((fderiv ℝ Ψ (L z)).comp L) := by
    have difP := ((dΨ (L z) (incl hz)).contDiffAt (isOpen_ball.mem_nhds (incl hz))).differentiableAt (by simp)
    have dp : HasFDerivAt P (coordinateToEuclidean.comp ((fderiv ℝ Ψ (L z)).comp L)) z :=
      coordinateToEuclidean.hasFDerivAt.comp z (difP.hasFDerivAt.comp z L.hasFDerivAt)
    have unique := (uniqueDiffOn_convex (convex_closedBall (0:ℂ) 1) (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0,mem_ball_self zero_lt_one⟩)) z hz
    have same := fderivWithin_congr' (𝕜 := ℝ) (fun w hw => eqP w hw : EqOn φ P (closedBall 0 1)) hz
    rw [fderivWithin_eq_fderiv unique (dφ.differentiable (by simp) z),
      fderivWithin_eq_fderiv unique dp.differentiableAt] at same
    exact same.trans dp.fderiv
  refine ⟨φ,n,dφ,dn,?_,?_,?_⟩
  · intro z hz w hw he
    rw [eqP z hz,eqP w hw] at he
    exact Linj (iΨ (incl hz) (incl hw) (tube_coordinate_injective he))
  · intro z hz
    have entry := point (L z) (incl hz)
    refine ⟨?_,?_,(F.symm ⟨L z,incl hz⟩).1,hWV (F.symm ⟨L z,incl hz⟩).2,?_,?_⟩
    · rw [fd z hz]
      exact tube_coordinate_injective.comp (entry.2.1.comp Linj)
    · intro v
      rw [eqN z hz,fd z hz]
      exact entry.2.2.2.1 (L v)
    · rw [eqP z hz]
      exact congrArg coordinateToEuclidean entry.1
    · rw [eqN z hz]
      exact entry.2.2.2.2
  · intro k hk
    let u : W := ⟨k,hKW hk⟩
    let w : ℂ := (F u).1
    have ha : w∈A := ⟨u,hk,rfl⟩
    have hw : ‖w‖<σ := (mem_ball_zero_iff.mp (hsA ha)).trans small
    have hdiv : w/(σ:ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,norm_div,ns,div_lt_one pos]; exact hw
    refine ⟨w/(σ:ℂ),hdiv,?_⟩
    rw [eqP _ (ball_subset_closedBall hdiv)]
    change coordinateToEuclidean (Ψ (L _))=_
    rw [Lapp,mul_div_cancel₀ _ ne]
    have ip := (point w (F u).2).1
    exact congrArg coordinateToEuclidean (ip.trans (by change Y (F.symm (F u)).1 = _; rw [F.symm_apply_apply]))
end
end TwoAxisHelicoid.Paper
