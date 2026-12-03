import TwoAxisHelicoid.CompactCapVelocityExtension
import TwoAxisHelicoid.DiskCapRadialDerivatives
import TwoAxisHelicoid.PhysicalHeightSectionVelocity
import TwoAxisHelicoid.CylinderBoundaryTangentLog

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped InnerProductSpace Topology ContDiff

/-- Measured geometric data for two horizontal disk sections and two
lateral boundary curves in one parameter chart. For each height the
lateral points are distinct and their radial normal components point in
the indicated directions. -/
structure PhysicalCylinderSections (Y : ℂ → Fin 3 → ℝ) (U : Set ℂ) where
  cap : Bool → ℝ → ℂ
  capIn : ∀ i s, s∈Icc (0:ℝ) 1 → cap i s∈U
  capSmooth : ∀ i s, s∈Icc (0:ℝ) 1 → ContDiffAt ℝ 1 (cap i) s
  capSpeed : ∀ i s, s∈Icc (0:ℝ) 1 → deriv (cap i) s≠0
  capSimple : ∀ i, InjOn (cap i) (Icc (0:ℝ) 1)
  height : Bool → ℝ
  capLevel : ∀ i s, s∈Icc (0:ℝ) 1 → ∀ᶠ t in 𝓝 s, Y (cap i t) 2=height i
  left : C(unitInterval,ℂ)
  right : C(unitInterval,ℂ)
  leftIn : ∀ y, left y∈U
  rightIn : ∀ y, right y∈U
  bottom : left 0=cap false 0 ∧ right 0=cap false 1
  top : left 1=cap true 0 ∧ right 1=cap true 1
  separate : ∀ y, left y≠right y
  sideLevel : ∀ y, Y (left y) 2=Y (right y) 2
  radius : ℝ
  wall : ∀ y, ‖levelHorizontalProjection (Y (left y))‖=radius ∧
    ‖levelHorizontalProjection (Y (right y))‖=radius
  disk : ∀ i s, s∈Icc (0:ℝ) 1 → ‖levelHorizontalProjection (Y (cap i s))‖≤radius
  transverse : ∀ y,
    0<⟪-levelHorizontalProjection (Y (left y)),horizontalLevelDirection Y (left y)⟫_ℝ ∧
    0<⟪levelHorizontalProjection (Y (right y)),horizontalLevelDirection Y (right y)⟫_ℝ

/-- A single square logarithm of the actual horizontal tangent on all
four measured sections. The proof derives cap embeddedness, the sign
along each cap, and both signs of the endpoint derivative from the
spatial immersion and the closed-disk constraint. -/
theorem physical_cylinder_boundary_field {Y : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (emb : InjOn Y U)
    (patch : ∀ z∈U, ContDiffAt ℝ 2 Y z ∧ Function.Injective (fderiv ℝ Y z) ∧
      ComplexNull (immersionComplexCoefficient Y z) ∧ immersionComplexCoefficient Y z 2≠0)
    (A : PhysicalCylinderSections Y U) :
    ∃ F : C(unitInterval × unitInterval,ℂ),
      (∀ s : unitInterval, exp (F (s,0))=horizontalLevelDirection Y (A.cap false (s:ℝ)) ∧
        exp (F (s,1))=horizontalLevelDirection Y (A.cap true (s:ℝ))) ∧
      ∀ y : unitInterval, exp (F (0,y))=horizontalLevelDirection Y (A.left y) ∧
        exp (F (1,y))=horizontalLevelDirection Y (A.right y) := by
  let K := Icc (0:ℝ) 1
  let P := levelHorizontalProjection
  let T := horizontalLevelDirection Y
  let γ (i : Bool) := P ∘ Y ∘ A.cap i
  have sm (i : Bool) (s : ℝ) (hs : s∈K) : ContDiffAt ℝ 1 (γ i) s :=
    P.contDiff.contDiffAt.comp s (((patch _ (A.capIn i s hs)).1.of_le (by norm_num)).comp s (A.capSmooth i s hs))
  have vc (i : Bool) : ContinuousOn (deriv (γ i)) K := fun s hs =>
    ((sm i s hs).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  choose g gs ge using fun i => compact_cap_velocity_extension (γ i)
    (fun s hs => (sm i s hs).differentiableAt (by simp)) (vc i)
  have zs : (0:ℝ)∈K := left_mem_Icc.mpr zero_le_one
  have os : (1:ℝ)∈K := right_mem_Icc.mpr zero_le_one
  have regular (i : Bool) (s : ℝ) (hs : s∈K) : deriv (g i) s≠0 ∧ (T (A.cap i s)/deriv (g i) s).im=0 := by
    rw [(ge i s hs).2]
    obtain ⟨dy,inj,_⟩ := patch _ (A.capIn i s hs)
    exact physical_height_section_velocity (dy.differentiableAt (by norm_num)) inj
      ((A.capSmooth i s hs).differentiableAt (by simp)) (A.capSpeed i s hs) (A.capLevel i s hs)
  have one (i : Bool) : InjOn (g i) K := by
    have orig : InjOn (γ i) K := physical_height_section_projection_injective
      (emb.mono (image_subset_iff.mpr (A.capIn i))) (A.capSimple i)
      (fun s hs => (A.capLevel i s hs).self_of_nhds)
    intro x hx y hy eq
    exact orig hx hy (((ge i x hx).1.symm.trans eq).trans (ge i y hy).1)
  have cY : ContinuousOn Y U := fun z hz => (patch z hz).1.continuousAt.continuousWithinAt
  have cT : ContinuousOn T U := fun z hz => (level_direction_continuousAt (patch z hz).1 (patch z hz).2.1).continuousWithinAt
  have nT (z : ℂ) (hz : z∈U) : T z≠0 := level_direction_ne_zero_of_height
    ((patch z hz).1.differentiableAt (by norm_num)) (patch z hz).2.2.1 (patch z hz).2.2.2
  let C (i : Bool) : C(unitInterval,ℂ) := ⟨fun s => T (A.cap i s), cT.comp_continuous
    (continuous_iff_continuousAt.mpr fun s => (A.capSmooth i s s.2).continuousAt.comp continuous_subtype_val.continuousAt)
    (fun s => A.capIn i s s.2)⟩
  let p : C(unitInterval,ℂ) := ⟨fun y => P (Y (A.left y)),P.continuous.comp (cY.comp_continuous A.left.continuous A.leftIn)⟩
  let q : C(unitInterval,ℂ) := ⟨fun y => P (Y (A.right y)),P.continuous.comp (cY.comp_continuous A.right.continuous A.rightIn)⟩
  let v : C(unitInterval,ℂ) := ⟨fun y => T (A.left y),cT.comp_continuous A.left.continuous A.leftIn⟩
  let w : C(unitInterval,ℂ) := ⟨fun y => T (A.right y),cT.comp_continuous A.right.continuous A.rightIn⟩
  have ends0 : p 0=g false 0 ∧ q 0=g false 1 ∧ v 0=C false 0 ∧ w 0=C false 1 := by
    exact ⟨(congrArg (P ∘ Y) A.bottom.1).trans (ge false 0 zs).1.symm,
      (congrArg (P ∘ Y) A.bottom.2).trans (ge false 1 os).1.symm,
      congrArg T A.bottom.1,congrArg T A.bottom.2⟩
  have ends1 : p 1=g true 0 ∧ q 1=g true 1 ∧ v 1=C true 0 ∧ w 1=C true 1 := by
    exact ⟨(congrArg (P ∘ Y) A.top.1).trans (ge true 0 zs).1.symm,
      (congrArg (P ∘ Y) A.top.2).trans (ge true 1 os).1.symm,
      congrArg T A.top.1,congrArg T A.top.2⟩
  have caps (i : Bool) : ‖g i 0‖=A.radius ∧ ‖g i 1‖=A.radius := by
    cases i
    · rw [←ends0.1,←ends0.2.1]
      exact A.wall 0
    · rw [←ends1.1,←ends1.2.1]
      exact A.wall 1
  have disk (i : Bool) (s : ℝ) (hs : s∈K) : ‖g i s‖≤‖g i 0‖ ∧ ‖g i s‖≤‖g i 1‖ := by
    rw [(caps i).1,(caps i).2,(ge i s hs).1]
    exact ⟨A.disk i s hs,A.disk i s hs⟩
  have trans (y : unitInterval) : 0<⟪-p y,v y⟫_ℝ ∧ 0<⟪q y,w y⟫_ℝ := A.transverse y
  have fieldEnd (i : Bool) : 0<⟪-g i 0,C i 0⟫_ℝ ∧ 0<⟪g i 1,C i 1⟫_ℝ := by
    cases i
    · simpa only [ends0.1,ends0.2.1,ends0.2.2.1,ends0.2.2.2] using trans 0
    · simpa only [ends1.1,ends1.2.1,ends1.2.2.1,ends1.2.2.2] using trans 1
  have strict (i : Bool) : 0<⟪-g i 0,deriv (g i) 0⟫_ℝ ∧ 0<⟪g i 1,deriv (g i) 1⟫_ℝ := by
    have weak := disk_cap_endpoint_radial_signs (g i) ((gs i).differentiable (by simp) 0)
      ((gs i).differentiable (by simp) 1) (disk i)
    exact ⟨lt_of_le_of_ne weak.1 (cap_parallel_radial_ne_zero (regular i 0 zs).1 (regular i 0 zs).2 (fieldEnd i).1.ne').symm,
      lt_of_le_of_ne weak.2 (cap_parallel_radial_ne_zero (regular i 1 os).1 (regular i 1 os).2 (fieldEnd i).2.ne').symm⟩
  have positive (i : Bool) (s : unitInterval) : ∃ r : ℝ, 0<r ∧ C i s=(r:ℂ)*deriv (g i) (s:ℝ) := by
    let V : C(unitInterval,ℂ) := ⟨fun t => deriv (g i) (t:ℝ),(gs i).continuous_deriv_one.comp continuous_subtype_val⟩
    have ratio := horizontal_arc_ratio_positive (C i) V (fun t => nT _ (A.capIn i t t.2))
      (fun t => (regular i t t.2).1) (fun t => (regular i t t.2).2) (fieldEnd i).1 (strict i).1 s
    refine ⟨(C i s/V s).re,ratio,?_⟩
    have real : (((C i s/V s).re:ℝ):ℂ)=C i s/V s := Complex.ext rfl (regular i s s.2).2.symm
    rw [real]
    exact (div_mul_cancel₀ _ (regular i s s.2).1).symm
  have sep (y : unitInterval) : p y≠q y := by
    intro eq
    apply A.separate y (emb (A.leftIn y) (A.rightIn y) ?_)
    funext j
    fin_cases j
    · exact congrArg Complex.re eq
    · exact congrArg Complex.im eq
    · exact A.sideLevel y
  exact cylinder_boundary_direction_field_log g gs one (fun i s hs => (regular i s hs).1) disk C positive
    (fun i => (strict i).1) (fun i => (strict i).2) p q v w
    (fun y => (A.wall y).1.trans (A.wall y).2.symm) sep ends0 ends1 trans

end TwoAxisHelicoid
