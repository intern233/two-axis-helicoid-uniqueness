import TwoAxisHelicoid.PaperSpinFiniteCriticalPropagation
import TwoAxisHelicoid.PaperSpinExtremumSlabParity
import TwoAxisHelicoid.PaperSpinSimpleMorseDefiner
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_single_morse_critical_height_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {p:Y} (critical:¬spinSurfaceRegularAt f p) (morse:spinSurfaceMorseAt f p)
    {η:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (f p-η) (f p+η)))
    (regular:∀y,f y∈Icc (f p-η) (f p+η)→y≠p→spinSurfaceRegularAt f y):
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:ZMod 2,
      spinRealizedOn E μ sq (f ⁻¹' {f p-e}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {f p+e}) z :=by
  obtain ⟨s,t,R,c,ss,tt,rp,pc,cen,disk,model⟩:=spin_critical_actual_coordinate_disk sf morse critical
  have same:s=t ∨ t= -s:=by
    have z:(s-t)*(s+t)=0:=by nlinarith
    rcases mul_eq_zero.mp z with z|z
    · left;linarith
    · right;linarith
  rcases same with rfl|es
  · refine ⟨min η (R^2),lt_min positive (sq_pos_of_pos rp),?_⟩
    intro e he z
    obtain ⟨range,small⟩:=lt_min_iff.mp he.2
    let r:=Real.sqrt e
    have rr:r^2=e:=Real.sq_sqrt he.1.le
    have pos:0<r:=Real.sqrt_pos.mpr he.1
    have rR:r<R:=by nlinarith
    have sub:Icc (f p-r^2) (f p+r^2)⊆Icc (f p-η) (f p+η):=by
      rintro q ⟨h₁,h₂⟩;constructor <;> linarith
    have ck:IsCompact (f ⁻¹' Icc (f p-r^2) (f p+r^2)):=compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) (preimage_mono sub)
    have key:=spin_definite_critical_slab_preserves_total E μ sq sf c disk ss pos rR model ck
      (fun y hy ys=>regular y (sub hy) (fun eq=>ys (eq ▸ pc))) z
    rw [rr] at key
    have zz:(s-1)*(s+1)=0:=by nlinarith
    rcases mul_eq_zero.mp zz with z₁|z₁
    · rw [show s=1 by linarith,one_mul] at key;exact key
    · rw [show s= -1 by linarith,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg] at key;exact key.symm
  · apply spin_saddle_critical_slab_preserves_total E μ sq sf positive compact c pc cen rp disk ss _ regular
    intro y ys
    rw [model y ys,es];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_single_morse_critical_height_preserves_total
