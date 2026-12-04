import TwoAxisHelicoid.PaperRawRemovableMinimalGerm
import TwoAxisHelicoid.PaperC1DiskLimitContact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
open scoped Topology ContDiff

/-- A regular minimal patch that, away from one parameter, takes values
in one regular leaf of the original blowdown atlas. -/
structure RawLeafMinimalPatch {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (U : Set ℂ) where
  toFun : ℂ→Fin 3→ℝ
  center : ℂ
  leafPoint : E3
  leafPoint_mem : leafPoint ∈ L \ S
  smoothAt : ∀ z∈U,ContDiffAt ℝ 2 toFun z
  immersive : ∀ z∈U,Injective (fderiv ℝ toFun z)
  minimal : ∀ z∈U,coordinateMeanCurvature toFun z=0
  punctured : ∀ z∈U,z≠center → coordinateToEuclidean (toFun z)∈A.leaf leafPoint

variable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ}
  {S L : Set E3} {A : BlowdownRegularAtlas s a l S L} {U V : Set ℂ}

theorem RawLeafMinimalPatch.punctured_at (P : RawLeafMinimalPatch A U) (ou : IsOpen U)
    {w : ℂ} (hw : w∈U) : ∀ᶠ z in 𝓝 w,z≠w → coordinateToEuclidean (P.toFun z)∈A.leaf P.leafPoint := by
  by_cases eq : w=P.center
  · filter_upwards [ou.mem_nhds hw] with z hz
    exact fun ne => P.punctured z hz (eq ▸ ne)
  · filter_upwards [ou.mem_nhds hw,isOpen_compl_singleton.mem_nhds (show w∈{P.center}ᶜ from eq)] with z hz ne
    exact fun _ => P.punctured z hz ne

theorem RawLeafMinimalPatch.equal_tangents_at_contact (finer : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (P : RawLeafMinimalPatch A U) (Q : RawLeafMinimalPatch A V) (ou : IsOpen U) (ov : IsOpen V)
    {z w : ℂ} (hz:z∈U) (hw:w∈V) (meet:P.toFun z=Q.toFun w) :
    (fderiv ℝ P.toFun z).range=(fderiv ℝ Q.toFun w).range := by
  exact (raw_punctured_regular_minimal_disks_have_unique_physical_germ finer A regular
    P.leafPoint_mem Q.leafPoint_mem P.toFun Q.toFun rfl (congrArg coordinateToEuclidean meet.symm)
    (P.smoothAt z hz) (Q.smoothAt w hw) (P.immersive z hz) (Q.immersive w hw)
    (Filter.mem_of_superset (ou.mem_nhds hz) (fun t ht => P.minimal t ht))
    (Filter.mem_of_superset (ov.mem_nhds hw) (fun t ht => Q.minimal t ht))
    (P.punctured_at ou hz) (Q.punctured_at ov hw)).1

/-- The contact tangent law on a raw atlas is closed under C¹ convergence
of its actual once-punctured leaf patches, even if the regular leaves
vary with the patches. -/
theorem raw_patch_limits_have_equal_tangents_at_contact (finer : (l : Filter ℕ)≤atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {ι : Type*} {filt : Filter ι} [filt.NeBot] (P : ι→RawLeafMinimalPatch A U)
    (Q : ι→RawLeafMinimalPatch A V) (ou : IsOpen U) (ov : IsOpen V)
    {X Y : ℂ→Fin 3→ℝ} (sx : ∀ z∈U,ContDiffAt ℝ 1 X z) (sy : ∀ w∈V,ContDiffAt ℝ 1 Y w)
    (cx : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (P i).toFun) (fderiv ℝ X) filt U)
    (cy : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (Q i).toFun) (fderiv ℝ Y) filt V)
    {z w : ℂ} (hz:z∈U) (hw:w∈V) (vx:Tendsto (fun i=>(P i).toFun z) filt (𝓝 (X z)))
    (vy:Tendsto (fun i=>(Q i).toFun w) filt (𝓝 (Y w))) (meet:X z=Y w)
    (ix : Injective (fderiv ℝ X z)) (iy : Injective (fderiv ℝ Y w)) :
    (fderiv ℝ X z).range=(fderiv ℝ Y w).range := by
  apply c1_disk_limits_tangent_at_contact (fun i=>(P i).toFun) (fun i=>(Q i).toFun)
    ou ov sx sy (fun i t ht=>((P i).smoothAt t ht).differentiableAt two_ne_zero)
    (fun i t ht=>((Q i).smoothAt t ht).differentiableAt two_ne_zero) cx cy _ hz hw vx vy meet ix iy
  exact Eventually.of_forall fun i _ ht _ hu => (P i).equal_tangents_at_contact finer regular (Q i) ou ov ht hu
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_patch_limits_have_equal_tangents_at_contact
