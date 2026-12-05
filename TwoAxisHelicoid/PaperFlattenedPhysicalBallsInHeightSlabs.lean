import TwoAxisHelicoid.PaperCompactHalfspaceBall
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem exists_transverse_contraction_preserving_height {n:E3} (unit:‖n‖=1)
    {ε:ℝ} (ep:0<ε) : ∃ T:E3 ≃L[ℝ] E3,
      (∀ z, T z = (inner ℝ n z) • n + ε • (z-(inner ℝ n z) • n)) ∧
      ∀ z, inner ℝ n (T z) = inner ℝ n z := by
  let P := (innerSL ℝ n).smulRight n
  let F := P + ε • (ContinuousLinearMap.id ℝ E3 - P)
  have formula (z:E3) : F z = (inner ℝ n z) • n + ε • (z-(inner ℝ n z) • n) := rfl
  have nn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have height (z:E3) : inner ℝ n (F z) = inner ℝ n z := by
    rw [formula,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right,nn,mul_one,sub_self,mul_zero,add_zero]
  have inj : Injective F.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change F z=0 at hz
    have zero : inner ℝ n z=0 := by rw [←height z,hz,inner_zero_right]
    rw [formula,zero,zero_smul,sub_zero,zero_add] at hz
    exact (smul_eq_zero.mp hz).resolve_left ep.ne'
  let T := (LinearEquiv.ofBijective F.toLinearMap ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv
  exact ⟨T,formula,height⟩

/-- Every compact subset of an open slab fits inside an ellipsoid
whose closure stays in the closed slab. The linear coordinates preserve
the prescribed normal height. -/
theorem compact_subset_of_open_height_slab_fits_in_physical_ellipsoid
    {K:Set E3} (compact:IsCompact K) (nonempty:K.Nonempty) {n:E3} (unit:‖n‖=1)
    {low high:ℝ} (inside:∀x∈K,inner ℝ n x∈Ioo low high) :
    ∃ (T:E3≃L[ℝ]E3) (c:E3) (r:ℝ), 0<r ∧ (∀z,inner ℝ n (T z)=inner ℝ n z) ∧
      K⊆T ⁻¹' ball c r ∧ T ⁻¹' closedBall c r⊆{z|inner ℝ n z∈Icc low high} := by
  let m := (low+high)/2
  let r := (high-low)/2
  obtain ⟨k,hk⟩ := nonempty
  have ord := (inside k hk).1.trans (inside k hk).2
  have rp : 0<r := by dsimp [r];linarith
  have ch := (innerSL ℝ n).continuous
  have ca : Continuous (fun z:E3=>|inner ℝ n z-m|) := (ch.sub continuous_const).abs
  obtain ⟨w,hw,mx⟩ := compact.exists_isMaxOn ⟨k,hk⟩ ca.continuousOn
  let v := |inner ℝ n w-m|
  have less : v<r := by
    have ⟨l,u⟩ := inside w hw
    apply abs_lt.mpr
    dsimp [m,r]
    constructor <;> linarith
  have ct : Continuous (fun z:E3=>z-(inner ℝ n z) • n) :=
    continuous_id.sub (ch.smul continuous_const)
  obtain ⟨B,bb⟩ := compact.exists_bound_of_continuousOn ct.continuousOn
  have bp : 0≤B := (norm_nonneg _).trans (bb k hk)
  let ε := (r-v)/(2*(B+1))
  have ep : 0<ε := div_pos (sub_pos.mpr less) (by positivity)
  have pr : ε*(2*(B+1))=r-v := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,form,height⟩ := exists_transverse_contraction_preserving_height unit ep
  refine ⟨T,m • n,r,rp,height,?_,?_⟩
  · intro z hz
    have mt : ‖ε • (z-(inner ℝ n z) • n)‖≤ε*B := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ep]
      exact mul_le_mul_of_nonneg_left (bb z hz) ep.le
    have e : T z-m • n = (inner ℝ n z-m) • n + ε • (z-(inner ℝ n z) • n) := by
      rw [form,sub_smul]; abel
    change dist (T z) (m • n)<r
    rw [dist_eq_norm,e]
    have bd := norm_add_le ((inner ℝ n z-m) • n) (ε • (z-(inner ℝ n z) • n))
    rw [norm_smul,Real.norm_eq_abs,unit,mul_one] at bd
    have mz : |inner ℝ n z-m|≤v := mx hz
    nlinarith only [bd,mt,mz,pr,ep,less]
  · intro z hz
    have nn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
    have heightBound := abs_real_inner_le_norm n (T z - m • n)
    rw [inner_sub_right,height,real_inner_smul_right,nn,mul_one,unit,one_mul] at heightBound
    have len : ‖T z-m • n‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using (show T z∈closedBall (m • n) r from hz)
    have bounds := abs_le.mp (heightBound.trans len)
    change low ≤ inner ℝ n z ∧ inner ℝ n z ≤ high
    dsimp only [m,r] at bounds
    constructor <;> linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_subset_of_open_height_slab_fits_in_physical_ellipsoid
