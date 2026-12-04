import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Two sets in one open halfspace whose closures both contain its full
boundary plane cannot be weakly separated by an affine plane. -/
theorem common_support_plane_excludes_affine_separator {A B:Set E3} {m:E3} (unit:‖m‖=1)
    (Apoint:∃ x∈A,0 < inner ℝ x m) (Bpoint:∃ x∈B,0 < inner ℝ x m)
    (fullA:{v:E3|inner ℝ v m=0}⊆closure A) (fullB:{v:E3|inner ℝ v m=0}⊆closure B) :
    ¬∃ (n:E3) (c:ℝ),‖n‖=1 ∧ (∀ x∈A,inner ℝ x n≤c) ∧ (∀ x∈B,c ≤ inner ℝ x n) := by
  rintro ⟨n,c,un,lo,hi⟩
  have low:closure A⊆{x:E3|inner ℝ x n≤c}:=closure_minimal (fun x hx=>lo x hx)
    (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have high:closure B⊆{x:E3|c ≤ inner ℝ x n}:=closure_minimal (fun x hx=>hi x hx)
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have eq (v:E3)(hv:inner ℝ v m=0):inner ℝ v n=c:=le_antisymm (low (fullA hv)) (high (fullB hv))
  have cz:c=0:=by simpa using (eq 0 (by simp)).symm
  subst c
  have par(v:E3):inner ℝ v n=inner ℝ v m*inner ℝ m n:=by
    have plane:inner ℝ (v-inner ℝ v m • m) m=0:=by
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
    have zero:=eq (v-inner ℝ v m • m) plane
    rw [inner_sub_left,real_inner_smul_left] at zero
    exact sub_eq_zero.mp zero
  obtain ⟨x,hx,pos⟩:=Apoint
  obtain ⟨y,hy,plus⟩:=Bpoint
  have signLo:=lo x hx
  have signHi:=hi y hy
  rw [par x] at signLo
  rw [par y] at signHi
  have mn:inner ℝ m n=0:=le_antisymm (nonpos_of_mul_nonpos_right signLo pos)
    (nonneg_of_mul_nonneg_right signHi plus)
  have absurd:=par n
  rw [mn,mul_zero,real_inner_self_eq_norm_sq,un] at absurd
  norm_num at absurd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.common_support_plane_excludes_affine_separator
