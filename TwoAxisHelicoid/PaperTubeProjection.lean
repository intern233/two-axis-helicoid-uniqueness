import TwoAxisHelicoid.PaperHelicoidUnitTube

/-! The actual nearest-point parameter projection and its normal derivative kernel.
Both assertions use the genuine Euclidean distance tube. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

def paperTubeProjection (x : E3) : ℝ × ℝ := (paperUnitTubeInverse x).1

theorem paperTubeProjection_contDiffAt {x : E3} (hx : x∈paperDistanceTube) :
    ContDiffAt ℝ ∞ paperTubeProjection x := (paperUnitTubeInverse_contDiffAt hx).fst

theorem paperTubeNormal_eq_projection (x : E3) :
    paperTubeNormal x=helicoidNormal 1 (paperTubeProjection x) := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [paperTubeNormal,helicoidNormalField,paperTubeProjection,paperUnitTubeInverse,
      paperTubeParameterCoordinates,standardHelicoidNormal,helicoidNormal,helicoidQ,
      add_comm,div_eq_mul_inv,mul_comm]

theorem paperTubeProjection_on_normal {b : ℝ × ℝ} {s : ℝ} (hs : |s|<1) :
    paperTubeProjection (helicoidMap 1 b+s • helicoidNormal 1 b)=b := by
  rw [← paperUnitTubeMap_eq_normal (b,s)]
  exact congrArg Prod.fst (paperUnitTube.left_inv hs)

theorem paperTubeProjection_nearest {x : E3} (hx : x∈paperDistanceTube) :
    dist x (helicoidMap 1 (paperTubeProjection x))=infDist x (helicoidSurface 1) := by
  let q := paperUnitTubeInverse x
  have hs : |q.2|<1 := paperUnitTube.map_target hx
  have he : paperUnitTubeMap q=x := paperUnitTube.right_inv hx
  have hp (r θ : ℝ) : euclideanHelicoid r θ=helicoidMap 1 (r,θ) := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [euclideanHelicoid,helicoidMap]
  have hd := euclideanHelicoidNormalMap_distance q.1.1 q.1.2 q.2
  change dist (paperUnitTubeMap q) (euclideanHelicoid q.1.1 q.1.2)=|q.2| at hd
  rw [he,hp] at hd
  have hi := paperUnitTube_infDist hs
  rw [← paperUnitTubeMap_eq_normal,he] at hi
  exact hd.trans hi.symm

theorem paperTubeProjection_unique_nearest {x y : E3} (hx : x∈paperDistanceTube)
    (hy : y∈helicoidSurface 1) (hd : dist x y=infDist x (helicoidSurface 1)) :
    y=helicoidMap 1 (paperTubeProjection x) := by
  obtain ⟨⟨u,φ⟩,rfl⟩ := hy
  let q := paperUnitTubeInverse x
  have hs : |q.2|<1 := paperUnitTube.map_target hx
  have he : paperUnitTubeMap q=x := paperUnitTube.right_inv hx
  have hi := paperUnitTube_infDist hs
  rw [← paperUnitTubeMap_eq_normal,he] at hi
  have hsq : helicoidSquaredDistance (helicoidNormalMap q.1.1 q.1.2 q.2) u φ=q.2^2 := by
    rw [helicoidSquaredDistance_eq_euclidean_dist]
    have hp : euclideanHelicoid u φ=helicoidMap 1 (u,φ) := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [euclideanHelicoid,helicoidMap]
    change dist (paperUnitTubeMap q) (euclideanHelicoid u φ)^2=q.2^2
    rw [he,hp,hd,hi,sq_abs]
  obtain ⟨hu,hφ⟩ := helicoidNormalMap_nearest_unique hs hsq
  rw [hu,hφ]
  rfl

theorem paperTubeProjection_fderiv {x v : E3} (hx : x∈paperDistanceTube) :
    fderiv ℝ paperTubeProjection x v=
      fderiv ℝ helicoidBaseCoordinates (paperTubeCoordinates x) (paperTubeCoordinates v) := by
  have hd := ((helicoidBaseCoordinates_contDiffAt
    ((paperTubeCoordinates_mem_target x).mpr hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      paperTubeCoordinates.hasFDerivAt
  rw [show fderiv ℝ paperTubeProjection x=
      (fderiv ℝ helicoidBaseCoordinates (paperTubeCoordinates x)).comp
        paperTubeCoordinates.toContinuousLinearMap from hd.fderiv]
  rfl

theorem paperTubeProjection_kernel_le_normal {x v : E3} (hx : x∈paperDistanceTube)
    (hv : fderiv ℝ paperTubeProjection x v=0) : ∃ c : ℝ,v=c • paperTubeNormal x := by
  rw [paperTubeProjection_fderiv hx] at hv
  obtain ⟨c,hc⟩ := helicoidBaseCoordinates_kernel_normal ((paperTubeCoordinates_mem_target x).mpr hx) hv
  refine ⟨c,?_⟩
  have h := congrArg coordinateToEuclidean hc
  rw [map_smul,paperTubeCoordinates_cartesian] at h
  exact h

theorem paperTubeProjection_normal_in_kernel {x : E3} (hx : x∈paperDistanceTube) :
    fderiv ℝ paperTubeProjection x (paperTubeNormal x)=0 := by
  let q := paperUnitTubeInverse x
  have hs : |q.2|<1 := paperUnitTube.map_target hx
  have he : helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1=x := by
    rw [← paperUnitTubeMap_eq_normal]
    exact paperUnitTube.right_inv hx
  have hγ : HasDerivAt (fun t : ℝ => helicoidMap 1 q.1+t • helicoidNormal 1 q.1)
      (helicoidNormal 1 q.1) q.2 := by
    simpa only [one_smul,id_eq] using!
      ((hasDerivAt_id q.2).smul_const (helicoidNormal 1 q.1)).const_add (helicoidMap 1 q.1)
  have hlocal : (fun t : ℝ => paperTubeProjection
      (helicoidMap 1 q.1+t • helicoidNormal 1 q.1)) =ᶠ[𝓝 q.2] (fun _ => q.1) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht
    exact paperTubeProjection_on_normal ht
  have hz := (hasDerivAt_const q.2 q.1).congr_of_eventuallyEq hlocal
  have hd := ((paperTubeProjection_contDiffAt (show
      helicoidMap 1 q.1+q.2 • helicoidNormal 1 q.1∈paperDistanceTube by rw [he];exact hx)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt q.2 hγ
  have h := hd.unique hz
  rw [he] at h
  rw [paperTubeNormal_eq_projection]
  exact h

theorem paperTubeProjection_kernel_iff {x v : E3} (hx : x∈paperDistanceTube) :
    fderiv ℝ paperTubeProjection x v=0 ↔ ∃ c : ℝ,v=c • paperTubeNormal x := by
  constructor
  · exact paperTubeProjection_kernel_le_normal hx
  · rintro ⟨c,rfl⟩
    rw [map_smul,paperTubeProjection_normal_in_kernel hx,smul_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperTubeProjection_unique_nearest
#print axioms TwoAxisHelicoid.Paper.paperTubeProjection_kernel_iff
