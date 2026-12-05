import TwoAxisHelicoid.PaperAllSufficientlyControlledRemoteUnitCurvatureCoresOfAnUnmarkedOriginalSurfaceHaveComparableSuccessorsInEveryOrientedHeightWindowWithOneUniformConstant
import TwoAxisHelicoid.PaperAllSheetsInAnyMultipleOfTheSelectedOriginalCurvatureLengthAdmitShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- Starting from curvature control only on a true intrinsic ball, the same successor
realizes the prescribed height displacement, comparable curvature and a bounded measured
path from the original core. Every material point in any prescribed number of *successor*
curvature radii is still bounded by twice the starting curvature. -/
theorem a_remote_intrinsically_controlled_original_core_has_shortly_accessible_comparable_successors_with_controlled_balls_in_their_own_curvature_units
    (s:PaperSurface)(H:ℝ){ε R:ℝ}(ep:0<ε)(rp:0<R):
    ∃K>0,∀b>0,∀p:s.carrier,
      let X:=coordinateToEuclidean ∘ s.position
      let W:=fun u:s.carrier=>b • X u
      let κ:=surfaceCurvatureScale (fun u=>b • s.position u)
      K<‖X p‖ → K<b*‖X p‖ → κ p=1 →
      (∀u:s.carrier,HasShortPhysicalPath W p u K→κ u≤2) →
      ∀n:E3,‖n‖=1→∃v:s.carrier,HasShortPhysicalPath W p v K ∧
        |inner ℝ (W v-W p) n-H|<ε ∧ 1<K*κ v ∧
        ∀u:s.carrier,dist (W u) (W v)<R/κ v → κ u≤2 ∧ HasShortPhysicalPath W p u K:=by
  obtain ⟨k,step⟩:=uniformly_comparable_original_curvature_cores_in_each_prescribed_oriented_height_window_of_every_sufficiently_controlled_remote_blowup_pair s H ep
  let T:ℝ:=(k:ℝ)+1+R*((k:ℝ)+1)
  have kt:0<(k:ℝ)+1:=by positivity
  have tp:0<T:=by dsimp only [T];positivity
  have kT:(k:ℝ)<T:=by dsimp only [T];linarith only [mul_pos rp kt]
  obtain ⟨C,J,cp,jp,build⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  obtain ⟨B,bp,cap⟩:=build s
  let K:=max ((k:ℝ)+1) (max (2*B) (max (2*J) (C+1)))
  have sK:(k:ℝ)+1≤K:=le_max_left _ _
  have bK:2*B≤K:=(le_max_left _ _).trans (le_max_right _ _)
  have jK:2*J≤K:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cK:C+1≤K:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,kt.trans_le sK,?_⟩
  intro b scale p X W κ far normalized unit intrinsic
  let Y:=centeredCurvatureDilation s.position p b
  let Z:=coordinateToEuclidean ∘ Y
  have eq(u:s.carrier):Z u=W u-W p:=by simp only [Z,Y,W,X,centeredCurvatureDilation,comp_apply,map_smul,map_sub,smul_sub]
  have length(u:s.carrier):‖Z u‖=dist (W u) (W p):=by rw [eq,dist_eq_norm]
  have cur(u:s.carrier):surfaceCurvatureScale Y u=κ u:=by
    rw [show Y=fun v=>b • (s.position v-s.position p) from rfl,positive_surface_dilation_curvature s.regular_charts s.minimal scale (s.position p)]
    symm
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal scale 0 u
  have room:b*B+J≤‖W p‖:=by
    change _≤‖b • X p‖
    rw [norm_smul,Real.norm_of_nonneg scale.le]
    nlinarith only [normalized,bK,jK,mul_lt_mul_of_pos_left (bK.trans_lt far) scale]
  have all(u:s.carrier)(close:dist (W u) (W p)<T):HasShortPhysicalPath W p u C ∧ κ u≤2:=by
    have h:=cap b scale p
    change 0<κ p → b*B+J/κ p≤‖W p‖ →
      (∀v,HasShortPhysicalPath W p v ((C+1)/κ p)→κ v≤2*κ p) →
      ∀v,dist (W v) (W p)<T/κ p → HasShortPhysicalPath W p v (C/κ p) ∧ κ v≤2*κ p at h
    rw [unit,div_one,div_one,div_one,div_one,mul_one] at h
    exact h zero_lt_one room (fun v path=>intrinsic v (path.mono cK)) u close
  have small:(k:ℝ)<K:=by linarith only [sK]
  intro n un
  obtain ⟨v,near,cv,hit⟩:=step b scale p (small.trans far) (small.trans normalized) ((cur p).trans unit)
    (fun u close=>by rw [cur];exact (all u (((length u) ▸ close).trans kT)).2) n un
  change ‖Z v‖<(k:ℝ) at near
  change 1<((k:ℝ)+1)*κ v at cv
  change |inner ℝ (Z v) n-H|<ε at hit
  have near':dist (W v) (W p)<(k:ℝ):=(length v) ▸ near
  have vp:0<κ v:=by by_contra! non;linarith only [cv,mul_nonpos_of_nonneg_of_nonpos kt.le non]
  have path:= (all v (near'.trans kT)).1
  have Csmall:C≤K:=by linarith only [cK]
  refine ⟨v,path.mono Csmall,(eq v) ▸ hit,cv.trans_le (mul_le_mul_of_nonneg_right sK vp.le),?_⟩
  intro u close
  have inv:R/κ v≤R*((k:ℝ)+1):=(div_le_iff₀ vp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left cv.le rp.le])
  have inT:dist (W u) (W p)<T:=by
    dsimp only [T]
    linarith only [dist_triangle (W u) (W v) (W p),near',close.trans_le inv]
  exact ⟨(all u inT).2,(all u inT).1.mono Csmall⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_remote_intrinsically_controlled_original_core_has_shortly_accessible_comparable_successors_with_controlled_balls_in_their_own_curvature_units

