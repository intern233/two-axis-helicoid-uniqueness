import TwoAxisHelicoid.PaperRegularLeafDiskTangent
import TwoAxisHelicoid.PaperRemovableTangentGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology Module InnerProductSpace
open scoped Topology ContDiff

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)

include finer regular

private theorem punctured_disk_actual_tangent {x : E3} (reg : x ∈ L \ S)
    (X : ℂ → Fin 3 → ℝ) {u : ℂ}
    (hx : ∀ᶠ z in 𝓝 u,∀ j,HarmonicAt (fun w => X w j) z)
    (ix : Injective (fderiv ℝ X u))
    (px : ∀ᶠ z in 𝓝 u,z≠u → coordinateToEuclidean (X z) ∈ A.leaf x) :
    ∀ᶠ z in 𝓝 u, z≠u →
      (fderiv ℝ X z).range=A.tangentPlane (coordinateToEuclidean (X z)) := by
  have sm (w) (h:∀ j,HarmonicAt (fun z => X z j) w) : AnalyticAt ℝ X w :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (h j)
  have ni : ∀ᶠ z in 𝓝 u,Injective (fderiv ℝ X z) :=
    ((sm u hx.self_of_nhds).contDiffAt.continuousAt_fderiv (n:=1) one_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ix)
  obtain ⟨U,sub,ou,uin⟩ := _root_.mem_nhds_iff.mp ((hx.and px).and ni)
  filter_upwards [ou.mem_nhds uin] with z hz
  intro ne
  let W := U \ {u}
  have ow : IsOpen W := ou.sdiff isClosed_singleton
  have into (w) (hw:w∈W) : coordinateToEuclidean (X w)∈A.leaf x := (sub hw.1).1.2 hw.2
  have zw : z∈W := ⟨hz,ne⟩
  have dz := raw_regular_leaf_disk_tangent finer A regular reg X ow
    (fun w hw => (sm w (sub hw.1).1.1).contDiffAt) into zw
  apply Submodule.eq_of_le_of_finrank_eq dz
  rw [LinearMap.finrank_range_of_inj (sub hz).2,Complex.finrank_real_complex,
    A.tangentPlane_finrank (A.leaf_subset_regular reg (into z zw))]

/-- At any common center in a raw blowdown all regular harmonic conformal
disk extensions from regular leaves agree as physical surface germs. Both
directions of local containment apply inside arbitrarily small parameter
neighborhoods. The disk tangents at their centers coincide as well. -/
theorem raw_punctured_harmonic_minimal_disks_have_unique_germ
    {x y o : E3} (xr : x ∈ L \ S) (yr : y ∈ L \ S)
    (X Y : ℂ → Fin 3 → ℝ) {u v : ℂ}
    (xc : coordinateToEuclidean (X u)=o) (yc : coordinateToEuclidean (Y v)=o)
    (hx : ∀ᶠ z in 𝓝 u,(∀ j,HarmonicAt (fun w => X w j) z) ∧ ConformalCoordinateDerivatives X z)
    (hy : ∀ᶠ z in 𝓝 v,(∀ j,HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z)
    (ix : Injective (fderiv ℝ X u)) (iy : Injective (fderiv ℝ Y v))
    (px : ∀ᶠ z in 𝓝 u,z ≠ u → coordinateToEuclidean (X z) ∈ A.leaf x)
    (py : ∀ᶠ z in 𝓝 v,z ≠ v → coordinateToEuclidean (Y z) ∈ A.leaf y) :
    (fderiv ℝ X u).range=(fderiv ℝ Y v).range ∧
    (∀ V ∈ 𝓝 v,∀ᶠ z in 𝓝 u,X z ∈ Y '' V) ∧
    (∀ U ∈ 𝓝 u,∀ᶠ z in 𝓝 v,Y z ∈ X '' U) := by
  apply minimal_disks_germ_of_punctured_tangent_contacts (surfaceCartesianEquiv.symm.injective (xc.trans yc.symm)) hx hy ix iy
  have tx := punctured_disk_actual_tangent finer A regular xr X (hx.mono (fun _ h=>h.1)) ix px
  have ty := punctured_disk_actual_tangent finer A regular yr Y (hy.mono (fun _ h=>h.1)) iy py
  have centerOnly {Z : ℂ → Fin 3 → ℝ} {d : ℂ}
      (sm : AnalyticAt ℝ Z d) (inj : Injective (fderiv ℝ Z d)) :
      ∀ᶠ z in 𝓝 d,Z z=Z d → z=d := by
    obtain ⟨g,U,ou,du,_,back⟩ := smooth_local_left_inverse sm.contDiffAt inj
    filter_upwards [ou.mem_nhds du] with z hz
    intro eq
    exact (back z hz).symm.trans ((congrArg g eq).trans (back d du))
  have meet := surfaceCartesianEquiv.symm.injective (xc.trans yc.symm)
  have cx := centerOnly (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hx.self_of_nhds.1 j))) ix
  have cy := centerOnly (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (hy.self_of_nhds.1 j))) iy
  apply mem_nhds_prod_iff.mpr
  refine ⟨_,tx.and cx,_,ty.and cy,?_⟩
  rintro ⟨p,q⟩ ⟨⟨tx',cx'⟩,⟨ty',cy'⟩⟩ other eq
  have same := congrArg coordinateToEuclidean eq
  have pu : p ≠ u := by
    rintro rfl
    exact other (Prod.ext rfl (cy' (eq.symm.trans meet)))
  have qv : q ≠ v := by
    rintro rfl
    exact pu (cx' (eq.trans meet.symm))
  exact (tx' pu).trans ((congrArg A.tangentPlane same).trans (ty' qv).symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_punctured_harmonic_minimal_disks_have_unique_germ
