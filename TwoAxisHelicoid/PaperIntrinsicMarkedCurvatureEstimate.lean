import TwoAxisHelicoid.PaperPositiveLeafNormalizedCurvatureChart
import TwoAxisHelicoid.PaperConicalContactGaussCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- In the actual proper positive embedded leaf, one-sided support and
a curvature bound on a physical ball force a sharper bound at its center.
The normalized Gauss chart and its orthonormal frame are both constructed. -/
theorem positive_leaf_marked_curvature_estimate
    (Z:ℂ→E3)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z))
    (emb:Topology.IsEmbedding (fun q:cm1OpenDisk 1=>Z q))(m:E3)(unit:‖m‖=1)
    (closedSide:∀z∈closure (range (fun q:cm1OpenDisk 1=>Z q)),0 < inner ℝ z m → z∈range (fun q:cm1OpenDisk 1=>Z q))
    (p:cm1OpenDisk 1){κ slope d:ℝ}(yp:0<‖Z p‖)(kp:0≤κ)(k1:κ<1)(lp:0<slope)
    (support:∀(γ:unitInterval→E3)(K:ℝ≥0),LipschitzWith K γ → γ 0=Z p → ‖γ 1‖≤1 →
      (∀t,γ t∈range (fun q:cm1OpenDisk 1=>Z q)) →
        inner ℝ (γ 1-Z p) (m-(κ/‖Z p‖) • Z p)≤4*(K:ℝ)/slope+κ*‖γ 1-Z p‖^2/(2*‖Z p‖))
    (dp:0<d)(inside:d < inner ℝ (Z p) m)(room:‖Z p‖+20*d*(1/4096)≤1)
    (bounded:∀q:cm1OpenDisk 1,HasShortPhysicalPath (fun t:cm1OpenDisk 1=>Z t) p q (d*(1/32)) → d*surfaceCurvatureScale (physicalDiskCartesian Z) q≤2):
    let r:ℝ:=1/4096
    d*surfaceCurvatureScale (physicalDiskCartesian Z) p ≤ 768*((80*r/slope+200*κ*r^2*(d/‖Z p‖))/(1-κ))/r^2:=by
  let w:=m-(κ/‖Z p‖) • Z p
  have norm:‖(κ/‖Z p‖) • Z p‖=κ:=by rw [norm_smul,Real.norm_of_nonneg (div_nonneg kp yp.le),div_mul_cancel₀ _ yp.ne']
  have wp:0<‖w‖:=(sub_pos.mpr k1).trans_le (by simpa only [w,unit,norm] using norm_sub_norm_le m ((κ/‖Z p‖) • Z p))
  let n:E3:= -(‖w‖⁻¹ • w)
  have un:‖n‖=1:=by rw [show n= -(‖w‖⁻¹ • w) from rfl,norm_neg,norm_smul,Real.norm_of_nonneg (inv_pos.mpr wp).le,inv_mul_cancel₀ wp.ne']
  obtain ⟨O,mark⟩:=exists_isometry_with_prescribed_third_coordinate n un
  obtain ⟨X,G,zero,an,data,im,cur⟩:=positive_leaf_normalized_curvature_chart Z geo emb m unit closedSide p O dp inside bounded
  have frame(v:Fin 3→ℝ):inner ℝ (O.symm (coordinateToEuclidean v)) w= -‖w‖*v 2:=by
    have b:=mark (O.symm (coordinateToEuclidean v))
    rw [O.apply_symm_apply] at b
    change v 2=inner ℝ (O.symm (coordinateToEuclidean v)) (-(‖w‖⁻¹ • w)) at b
    rw [inner_neg_right,real_inner_smul_right] at b
    calc
      _ = ‖w‖*(‖w‖⁻¹*inner ℝ (O.symm (coordinateToEuclidean v)) w):=by rw [←mul_assoc,mul_inv_cancel₀ wp.ne',one_mul]
      _ = _:=by rw [b];ring
  rw [←cur]
  exact conical_contact_actual_gauss_curvature yp unit kp k1 lp support (by norm_num) dp room zero an
    (fun z hz=>(data _ hz).1) (fun z hz=>(data _ hz).2) O.symm frame im
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_leaf_marked_curvature_estimate
