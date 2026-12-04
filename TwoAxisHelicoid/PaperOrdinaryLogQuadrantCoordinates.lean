import TwoAxisHelicoid.PaperLogQuadrantPhysicalSlope
import TwoAxisHelicoid.PaperEmbeddedSheetHeightOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Complex
open scoped Topology

/-- One oriented turn in the ordinary logarithmic plane advances the
closed-quadrant angular coordinate by one on the physical sheets. -/
theorem closedLogQuadrantCoordinates_turn {k:ℝ}(kn:k≠0)(z:ℂ)(hy:0≤z.im/k):
    let a:=closedLogQuadrantCoordinates k z
    closedLogQuadrantCoordinates k (z+(k:ℂ)*I)=
        (a.1,⟨(a.2:ℝ)+1,show 0≤(a.2:ℝ)+1 from add_nonneg a.2.2 zero_le_one⟩):=by
  apply Prod.ext <;> apply Subtype.ext
  · change max 0 (z+(k:ℂ)*I).re=max 0 z.re
    simp
  · change max 0 ((z+(k:ℂ)*I).im/k)=max 0 (z.im/k)+1
    have e:(z+(k:ℂ)*I).im/k=z.im/k+1:=by simp [add_div,kn]
    rw [e,max_eq_right hy,max_eq_right (by linarith)]

/-- A transverse complex coordinate, and the scalar height above its
orthogonal plane, recover the full physical point. -/
theorem normal_complex_projection_height_reconstruction (m:E3)(unit:‖m‖=1)
    (P:E3→L[ℝ]ℂ)(ker:∀v,P v=0 ↔ v∈range (fun t:ℝ=>t • m))
    (exactP:∀z:ℂ,P ((normalReferencePlaneCoordinates unit z):E3)=z)(y:E3):
    y=((normalReferencePlaneCoordinates unit (P y)):E3)+(inner ℝ y m) • m:=by
  let E:=normalReferencePlaneCoordinates unit
  have e:P (y-(E (P y):E3))=0:=by rw [map_sub,exactP,sub_self]
  obtain ⟨t,ht⟩:=(ker _).mp e
  have n:inner ℝ (E (P y):E3) m=0:=(normalReferencePlane_mem m _).mp (E (P y)).property
  have hh:=congrArg (fun v:E3=>inner ℝ v m) ht
  change inner ℝ (t • m) m=inner ℝ (y-(E (P y):E3)) m at hh
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,inner_sub_left,n,sub_zero] at hh
  change t • m=y-(E (P y):E3) at ht
  rw [←hh,ht]
  abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closedLogQuadrantCoordinates_turn
#print axioms TwoAxisHelicoid.Paper.normal_complex_projection_height_reconstruction
