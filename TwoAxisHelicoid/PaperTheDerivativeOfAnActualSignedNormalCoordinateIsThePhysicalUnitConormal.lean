import TwoAxisHelicoid.SignedCoreTubeCoordinate
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology RealInnerProductSpace ContDiff
/-- The real derivative of any signed tube coordinate is exactly the chosen
unit conormal, including for arbitrary nonconformal material parameters. -/
theorem the_differential_of_a_true_signed_normal_tube_coordinate_is_its_unit_normal
    {X N : ℂ → E3}{z : ℂ}{u:E3→ℝ}
    (sx:ContDiffAt ℝ 1 X z)(sn:ContDiffAt ℝ 1 N z)
    (inj:Function.Injective (fderiv ℝ X z))(unit:‖N z‖=1)
    (ortho:∀v,inner ℝ (fderiv ℝ X z v) (N z)=0)
    (du:DifferentiableAt ℝ u (X z))
    (law:∀ᶠ v:ℂ×ℝ in 𝓝 (z,0),u (X v.1+v.2 • N v.1)=v.2) :
    ∀w:E3,fderiv ℝ u (X z) w=inner ℝ w (N z) := by
  let p : ℂ × ℝ := (z,0)
  let P := ContinuousLinearMap.fst ℝ ℂ ℝ
  let S := ContinuousLinearMap.snd ℝ ℂ ℝ
  let D := (fderiv ℝ X z).comp P+S.smulRight (N z)
  let F := fun a : ℂ × ℝ => X a.1+a.2 • N a.1
  have dx := sx.hasStrictFDerivAt (by simp)
  have dn := sn.hasStrictFDerivAt (by simp)
  have d : HasStrictFDerivAt F D p := by
    have h := (dx.comp p P.hasStrictFDerivAt).add (S.hasStrictFDerivAt.smul (dn.comp p P.hasStrictFDerivAt))
    simpa only [show S p=0 from rfl,zero_smul,zero_add] using! h
  have one : ⟪N z,N z⟫=1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  have di : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,s⟩ eq
    change fderiv ℝ X z v+s • N z=0 at eq
    have h := congrArg (fun u => ⟪u,N z⟫) eq
    simp only [inner_add_left,real_inner_smul_left,ortho,one,inner_zero_left,zero_add,mul_one] at h
    subst s
    rw [zero_smul,add_zero] at eq
    exact Prod.ext (inj (eq.trans (map_zero _).symm)) rfl
  have dims : Module.finrank ℝ (ℂ × ℝ)=Module.finrank ℝ SurfaceEuclideanSpace := by
    rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,finrank_euclideanSpace_fin]
  have db : Function.Bijective D := ⟨di,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims (f := D.toLinearMap)).mp di⟩
  have atZero:F p=X z:=by simp [F,p]
  have du' : HasFDerivAt u (fderiv ℝ u (X z)) (F p) := by rw [atZero];exact du.hasFDerivAt
  have df:HasFDerivAt (u ∘ F) ((fderiv ℝ u (X z)).comp D) p :=
    du'.comp p d.hasFDerivAt
  have agree: HasFDerivAt (u ∘ F) S p := S.hasFDerivAt.congr_of_eventuallyEq law
  have h:=df.unique agree
  intro w
  obtain ⟨⟨v,t⟩,rfl⟩:=db.2 w
  have eq:=congrArg (fun q:(ℂ×ℝ)→L[ℝ]ℝ=>q (v,t)) h
  change fderiv ℝ u (X z) (fderiv ℝ X z v+t • N z)=t at eq
  change fderiv ℝ u (X z) (fderiv ℝ X z v+t • N z)=_
  rw [eq];change t=inner ℝ (fderiv ℝ X z v+t • N z) (N z)
  rw [inner_add_left,ortho,real_inner_smul_left,one,mul_one,zero_add]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_differential_of_a_true_signed_normal_tube_coordinate_is_its_unit_normal

