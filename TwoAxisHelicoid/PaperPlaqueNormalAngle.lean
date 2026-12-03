import TwoAxisHelicoid.CoreSheetPlaneConvergence
import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace
local notation "E" => SurfaceEuclideanSpace

/-- Choosing the sign of a nearby physical normal yields explicit bounds for its scalar and orthogonal projections, even as the prescribed direction varies across the chart. -/
theorem plaque_directed_normal_bounds {m n v:E} (unit:‖m‖=1) (near:coreNormalDistance m n<1/16)
    (vary:‖v-n‖<1/16) :
    1/2≤|⟪v,m⟫| ∧ ‖(normalReferencePlane m).orthogonalProjectionOnto v‖≤1/8 := by
  let π:=(normalReferencePlane m).orthogonalProjectionOnto
  have pm:π m=0:=by
    apply Subtype.ext
    rw [normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,
      real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self]
    rfl
  have sign:∃ w:E,(w=m ∨ w= -m) ∧ ‖w-n‖<1/16:=by
    rcases min_lt_iff.mp near with a|b
    · exact ⟨m,Or.inl rfl,a⟩
    · exact ⟨-m,Or.inr rfl,by rwa [show -m-n= -(m+n) by abel,norm_neg]⟩
  obtain ⟨w,sgn,wn⟩:=sign
  have vw:‖v-w‖≤1/8:=by
    have tri:=norm_add_le (v-n) (n-w)
    rw [sub_add_sub_cancel,norm_sub_rev n w] at tri
    linarith
  have wp:π w=0:=by rcases sgn with rfl|rfl <;> simp [pm]
  have len:‖π v‖≤1/8:=by
    have est:‖π (v-w)‖≤‖v-w‖:=(normalReferencePlane m).norm_orthogonalProjectionOnto_apply_le _
    rw [map_sub,wp,sub_zero] at est
    exact est.trans vw
  have inner:=abs_real_inner_le_norm (v-w) m
  rw [unit,mul_one,inner_sub_left] at inner
  have bound:=abs_le.mp (inner.trans vw)
  have one:⟪m,m⟫=1:=by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have scalar:1/2≤|⟪v,m⟫|:=by
    rcases sgn with s|s
    · rw [s,one] at bound
      linarith [le_abs_self ⟪v,m⟫]
    · rw [s,inner_neg_left,one] at bound
      linarith [neg_le_abs ⟪v,m⟫]
  exact ⟨scalar,len⟩

end TwoAxisHelicoid.Paper
