import TwoAxisHelicoid.PaperSpinSeparatedSlabStep
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [Nonempty Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- Transport between any two fibers in an entire compact regular slab,
preserving the embedded components and the actual spin value of each.
The result covers travel in either height direction. -/
theorem spin_separated_regular_slab_preserves_spin {f:Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {K L:Set Y} {a b r₀ r₁:ℝ} (ck:IsCompact K) (cl:IsClosed L) (sep:Disjoint K L)
    (slab:f ⁻¹' Icc a b⊆K ∪ L) (reg:∀y∈K,spinSurfaceRegularAt f y)
    (h₀:r₀∈Icc a b) (h₁:r₁∈Icc a b) {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y)
    (apart:spinEmbeddedFamilyApart u) (cover : (⋃ j,range (u j).curve.map)=K ∩ f ⁻¹' {r₀}) :
    ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧ (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {r₁} ∧
      ∀ j,(v j).curve.spinValue E μ sq=(u j).curve.spinValue E μ sq := by
  obtain ⟨δ,dp,step⟩ := spin_separated_regular_slab_single_step E μ sq sf ck cl sep slab reg
  obtain ⟨n,large⟩ := exists_nat_gt (|r₁-r₀|/δ)
  let N:=n+1
  have np : 0<(N:ℝ) := by dsimp [N];positivity
  let d:=(r₁-r₀)/N
  let height (k:ℕ) := r₀+k*d
  have small : |d|<δ := by
    rw [show |d|=|r₁-r₀| / N by simp [d,abs_div,abs_of_pos np],div_lt_iff₀ np]
    have ne : (n:ℝ)<(N:ℝ) := by dsimp [N];norm_num
    linarith [(div_lt_iff₀ dp).mp (large.trans ne),mul_comm δ (N:ℝ)]
  have inside (k:ℕ) (hk:k≤N) : height k∈Icc a b := by
    have ratio : (k:ℝ)/N∈Icc (0:ℝ) 1 := ⟨div_nonneg (by positivity) np.le,(div_le_one np).mpr (by exact_mod_cast hk)⟩
    have v := (convex_Icc a b : Convex ℝ (Icc a b)) h₀ h₁ (sub_nonneg.mpr ratio.2) ratio.1 (sub_add_cancel _ _)
    have eq : height k=(1-(k:ℝ)/N)*r₀+((k:ℝ)/N)*r₁ := by dsimp [height,d];ring
    exact eq ▸ v
  have drive (k:ℕ) (bound:k≤N) : ∃ v:J→SpinEmbeddedCircle Y,spinEmbeddedFamilyApart v ∧
      (⋃ j,range (v j).curve.map)=K ∩ f ⁻¹' {height k} ∧ ∀ j,(v j).curve.spinValue E μ sq=(u j).curve.spinValue E μ sq := by
    induction k with
    | zero => exact ⟨u,apart,by simpa [height] using cover,fun _=>rfl⟩
    | succ k ih =>
      have prev := (Nat.le_succ k).trans bound
      have eq : height (k+1)=height k+d := by dsimp [height];push_cast;ring
      obtain ⟨v,av,cv,sv⟩ := ih prev
      obtain ⟨w,aw,cw,sw⟩ := step (height k) d (inside k prev) (eq ▸ inside (k+1) bound) small J v av cv
      exact ⟨w,aw,eq ▸ cw,fun j=>(sw j).trans (sv j)⟩
  have last : height N=r₁ := by dsimp [height,d];field_simp;ring
  simpa only [last] using drive N le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_separated_regular_slab_preserves_spin
