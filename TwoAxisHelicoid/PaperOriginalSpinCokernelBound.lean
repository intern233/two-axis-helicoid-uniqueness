import TwoAxisHelicoid.PaperOriginalSpinSerreMap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex Module
open scoped Topology Manifold ContDiff

private theorem spinGeneralizedInverse {N H : Type*} [AddCommMonoid N] [Module ℂ N] [AddCommMonoid H] [Module ℂ H]
    (T : N →ₗ[ℂ] H) : ∃ g : H →ₗ[ℂ] N,∀ n,T (g (T n))=T n := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M:=N)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M:=H)
  obtain ⟨j,hj⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g,hg⟩ := j.exists_extend
  refine ⟨g,fun n=>?_⟩
  let r := T.rangeRestrict n
  have extend := LinearMap.ext_iff.mp hg r
  change g (T n)=j r at extend
  rw [extend]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hj r)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

/-- On every compact spin curve the actual smooth (0,1)-data carry a linear
obstruction with values in the dual of the original holomorphic spinors. Its
kernel is exactly the image of the actual Dolbeault differential. -/
theorem originalSpinCurve_dbar_cokernel_bound
    (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ) (A : SpinHolomorphicAtlas E μ) :
    let H := surfaceOriginalSpinH0 E μ hμ
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∀ P : SpinDbarPatchCover E,∃ B : spinDbarSmoothData P →ₗ[ℂ] Module.Dual ℂ H,
      ∀ f : spinDbarSmoothData P,B f=0 ↔ ∃ s : spinAtlasSmoothSections E,spinDbarOriginal E P s=f.val := by
  intro H
  have selected := originalSpinCurve_dbar_serre_map E μ hμ A
  let := A.fb
  let := A.vb
  let := A.ha
  intro P
  obtain ⟨T,_,zero⟩ := selected P
  obtain ⟨g,gi⟩ := spinGeneralizedInverse (N:=↥(spinDbarAnnihilator E P)) (H:=↥H) T
  let B : spinDbarSmoothData P →ₗ[ℂ] Module.Dual ℂ H := {
    toFun f := {
      toFun S := (g S).val f.val
      map_add' s t := by rw [map_add];rfl
      map_smul' a s := by rw [map_smul];rfl }
    map_add' s t := by apply LinearMap.ext;intro h;exact map_add (g h).val s.val t.val
    map_smul' a s := by apply LinearMap.ext;intro h;exact map_smul (g h).val a s.val }
  refine ⟨B,fun f=>?_⟩
  rw [originalSpinCurve_dbar_solvability P f.val f.property]
  constructor
  · intro condition L ann
    let n : spinDbarAnnihilator E P := ⟨L,ann⟩
    have compat : T (n+(-1:ℂ) • g (T n))=0 := by
      rw [map_add,map_smul,gi]
      calc
        _ = (1:ℂ) • T n + (-1:ℂ) • T n := by rw [one_smul]
        _ = ((1:ℂ)+(-1)) • T n := (add_smul _ _ _).symm
        _ = 0 := by rw [add_neg_cancel,zero_smul]
    have equal := zero _ compat f.val f.property
    change L f.val+(-1)*(g (T n)).val f.val=0 at equal
    rw [neg_one_mul,←sub_eq_add_neg] at equal
    have vanish := DFunLike.congr_fun condition (T n)
    exact (sub_eq_zero.mp equal).trans vanish
  · intro condition
    apply LinearMap.ext
    intro S
    exact condition (g S).val (g S).property

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_cokernel_bound
