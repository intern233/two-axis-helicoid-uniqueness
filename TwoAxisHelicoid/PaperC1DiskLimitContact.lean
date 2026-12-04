import TwoAxisHelicoid.C1RegularValuePersistence
import TwoAxisHelicoid.C1DifferenceLimits
import TwoAxisHelicoid.EmbeddedParameterNoTransverseCrossing
import TwoAxisHelicoid.FirstContactTangentPlanes

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Module Function
open scoped Topology ContDiff

/-- Two C¹ limits of immersed disks have the same tangent at contact when all approximating contacts have equal tangent planes. -/
theorem c1_disk_limits_tangent_at_contact
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (P Q : ι → ℂ → Fin 3 → ℝ) {f g : ℂ → Fin 3 → ℝ}
    {U V : Set ℂ} (openU : IsOpen U) (openV : IsOpen V)
    (sf : ∀ z∈U,ContDiffAt ℝ 1 f z) (sg : ∀ z∈V,ContDiffAt ℝ 1 g z)
    (df : ∀ i z,z∈U → DifferentiableAt ℝ (P i) z)
    (dg : ∀ i z,z∈V → DifferentiableAt ℝ (Q i) z)
    (cf : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (P i)) (fderiv ℝ f) l U)
    (cg : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Q i)) (fderiv ℝ g) l V)
    (contacts : ∀ᶠ i in l, ∀ a∈U,∀ b∈V,P i a=Q i b →
      (fderiv ℝ (P i) a).range=(fderiv ℝ (Q i) b).range)
    {z w : ℂ} (zU : z∈U) (wV : w∈V)
    (vf : Tendsto (fun i => P i z) l (𝓝 (f z)))
    (vg : Tendsto (fun i => Q i w) l (𝓝 (g w)))
    (equal : f z=g w)
    (injf : Injective (fderiv ℝ f z)) (injg : Injective (fderiv ℝ g w)) :
    (fderiv ℝ f z).range=(fderiv ℝ g w).range := by
  let F := fun x:ℂ × ℂ => f x.1-g x.2
  let G := fun i (x:ℂ × ℂ) => P i x.1-Q i x.2
  have dF (x:ℂ × ℂ) (hx:x∈U×ˢV) :
      HasFDerivAt F ((fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)-
        (fderiv ℝ g x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    (((sf _ hx.1).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub
      (((sg _ hx.2).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
  have dG (i:ι) (x:ℂ × ℂ) (hx:x∈U×ˢV) :
      HasFDerivAt (G i) ((fderiv ℝ (P i) x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)-
        (fderiv ℝ (Q i) x.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) x :=
    ((df i _ hx.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).sub
      ((dg i _ hx.2).hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
  by_contra different
  have onto : Surjective (fderiv ℝ F (z,w)) := by
    rw [(dF (z,w) ⟨zU,wV⟩).fderiv]
    intro y
    obtain ⟨u,v,h⟩ := difference_surjective_of_distinct_tangent_planes _ _ injf injg
      (by norm_num) different y
    exact ⟨(u,v),h⟩
  have smooth : ContDiffAt ℝ 1 F (z,w) :=
    ((sf z zU).comp (z,w) contDiffAt_fst).sub ((sg w wV).comp (z,w) contDiffAt_snd)
  have derivative := locally_uniform_derivative_difference
    (fun q hq => (sf q hq).differentiableAt one_ne_zero)
    (fun q hq => (sg q hq).differentiableAt one_ne_zero) df dg cf cg
  have pers := c1_regular_value_persists (openU.prod openV) ⟨zU,wV⟩
    ((openU.prod openV).mem_nhds ⟨zU,wV⟩) smooth onto
    (Eventually.of_forall fun i x hx => (dG i x hx).differentiableAt) (vf.sub vg) derivative
  obtain ⟨i,⟨⟨a,b⟩,⟨aU,bV⟩,hit,onto'⟩,contact⟩ := (pers.and contacts).exists
  have fzero : F (z,w)=0 := sub_eq_zero.mpr equal
  have actual : P i a=Q i b := sub_eq_zero.mp (hit.trans fzero)
  have same := contact a aU b bV actual
  rw [(dG i (a,b) ⟨aU,bV⟩).fderiv] at onto'
  let A := fderiv ℝ (P i) a
  let B := fderiv ℝ (Q i) b
  have surj : Surjective A := by
    intro y
    obtain ⟨⟨u,v⟩,eq⟩ := onto' y
    have vin : B v ∈ A.range := same.symm ▸ (show B v ∈ B.range from ⟨v,rfl⟩)
    obtain ⟨t,ht⟩ := vin
    refine ⟨u-t,?_⟩
    change A t=B v at ht
    rw [map_sub,ht]
    exact eq
  have dim := LinearMap.finrank_le_finrank_of_surjective (f:=A.toLinearMap) surj
  norm_num at dim
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.c1_disk_limits_tangent_at_contact
