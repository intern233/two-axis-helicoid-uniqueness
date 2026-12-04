import TwoAxisHelicoid.PaperPuncturedLeafTangentContact
import TwoAxisHelicoid.MinimalTangencyContactRigidity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold

/-- Two regular immersed minimal disks through the same point have other
intersections in every pair of parameter neighborhoods. This includes
high-order tangency and coincident disks. -/
theorem minimal_disk_intersection_has_no_isolated_pair
    {X Y : ℂ → Fin 3 → ℝ} {u v : ℂ} (meet : X u=Y v)
    (hx : ∀ᶠ z in 𝓝 u,(∀ j,HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 v,(∀ j,HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X u)) (iy : Injective (fderiv ℝ Y v))
    {U V : Set ℂ} (un : U ∈ 𝓝 u) (vn : V ∈ 𝓝 v) :
    ∃ p ∈ U, ∃ q ∈ V, (p,q) ≠ (u,v) ∧ X p=Y q := by
  by_contra none
  have only (p) (hp : p ∈ U) (q) (hq : q ∈ V) (eq : X p=Y q) : (p,q)=(u,v) := by
    by_contra diff
    exact none ⟨p,hp,q,hq,diff,eq⟩
  have sx : AnalyticAt ℝ X u := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j)
  have sy : AnalyticAt ℝ Y v := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 j)
  have tan : (fderiv ℝ X u).range=(fderiv ℝ Y v).range := by
    by_contra transverse
    exact none (transverse_surface_charts_meet_off_center_of_dim_three (by simp) meet
      sx.contDiffAt sy.contDiffAt ix iy transverse un vn)
  have contact : ∀ᶠ p in 𝓝 u, ∀ q ∈ V, X p=Y q →
      (fderiv ℝ X p).range=(fderiv ℝ Y q).range := by
    filter_upwards [un] with p hp
    intro q hq eq
    have pair := only p hp q hq eq
    rw [show p=u from congrArg Prod.fst pair,show q=v from congrArg Prod.snd pair]
    exact tan
  have incl := minimal_all_contacts_tangent_germs_coincide hx hy ix iy meet tan vn vn contact
  obtain ⟨p,ne,hp,⟨q,hq,eq⟩⟩ := ((show ∀ᶠ p : ℂ in 𝓝[≠] u,p ≠ u from self_mem_nhdsWithin).and
    (show ∀ᶠ p : ℂ in 𝓝[≠] u, p ∈ U ∧ X p ∈ Y '' V from nhdsWithin_le_nhds (inter_mem un incl))).exists
  exact ne (congrArg Prod.fst (only p hp q hq eq.symm))

/-- At one singular point at most one blowdown leaf can have a regular
removable minimal disk through the point. Neither the genus nor straight-axis
symmetries enter this contact argument. -/
theorem minimal_punctured_disk_germs_through_singular_have_same_leaf
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x y o : E3} (singular : o ∈ S)
    (xr : x ∈ L \ S) (yr : y ∈ L \ S) (X Y : ℂ → Fin 3 → ℝ)
    {u v : ℂ} (xc : coordinateToEuclidean (X u)=o) (yc : coordinateToEuclidean (Y v)=o)
    (hx : ∀ᶠ z in 𝓝 u,(∀ j,HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 v,(∀ j,HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X u)) (iy : Injective (fderiv ℝ Y v))
    (px : ∀ᶠ z in 𝓝 u,z ≠ u → coordinateToEuclidean (X z) ∈ A.leaf x)
    (py : ∀ᶠ z in 𝓝 v,z ≠ v → coordinateToEuclidean (Y z) ∈ A.leaf y) :
    A.leaf x = A.leaf y := by
  rcases A.leaf_eq_or_disjoint x y with same | apart
  · exact same
  exfalso
  have atCenter : X u=Y v := surfaceCartesianEquiv.symm.injective (xc.trans yc.symm)
  obtain ⟨p,hp,q,hq,other,eq⟩ := minimal_disk_intersection_has_no_isolated_pair atCenter hx hy ix iy px py
  have same := congrArg coordinateToEuclidean eq
  by_cases pu : p=u
  · subst p
    have qv : q ≠ v := fun h => other (Prod.ext rfl h)
    have reg := A.leaf_subset_regular yr (hq qv)
    exact reg.2 ((same.symm.trans xc).symm ▸ singular)
  by_cases qv : q=v
  · subst q
    have reg := A.leaf_subset_regular xr (hp pu)
    exact reg.2 ((same.trans yc).symm ▸ singular)
  exact disjoint_left.mp apart (hp pu) (same.symm ▸ hq qv)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_disk_intersection_has_no_isolated_pair
#print axioms TwoAxisHelicoid.Paper.minimal_punctured_disk_germs_through_singular_have_same_leaf
