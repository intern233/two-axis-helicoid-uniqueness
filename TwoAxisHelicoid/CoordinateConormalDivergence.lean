import TwoAxisHelicoid.CoordinateMeanCurvature
import TwoAxisHelicoid.PlaneBilinearLaplacian
import TwoAxisHelicoid.SurfaceDotLaplacian
import TwoAxisHelicoid.PlanarPositiveSupersolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The first variation of area of a minimal surface in an arbitrary
(not necessarily conformal) complex parameter.

For a regular smooth parametrized surface `Y` with first fundamental form
`E,F,G` and `D = √(EG-F²)`, the coordinate conormal fields
`(G Y_x - F Y_y)/D` and `(E Y_y - F Y_x)/D` are the area-density gradients.
Their coordinate divergence is the mean-curvature vector times `D`; at a
point of zero mean curvature it vanishes. Consequently the first variation
of area of a minimal parametrized surface vanishes for every compactly
supported variation field, whatever the parametrization.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory Matrix
open scoped Topology ContDiff

/-- The Gram determinant `EG-F²` of a parametrized surface. -/
noncomputable def coordinateGram (Y : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z 1)*(fderiv ℝ Y z I ⬝ᵥ fderiv ℝ Y z I)-
    (fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z I)^2

/-- The first coordinate conormal `(G Y_x - F Y_y)/√(EG-F²)`. -/
noncomputable def coordinateConormalX (Y : ℂ → Fin 3 → ℝ) (z : ℂ) : Fin 3 → ℝ :=
  (Real.sqrt (coordinateGram Y z))⁻¹ • ((fderiv ℝ Y z I ⬝ᵥ fderiv ℝ Y z I) • fderiv ℝ Y z 1-
    (fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z I) • fderiv ℝ Y z I)

/-- The second coordinate conormal `(E Y_y - F Y_x)/√(EG-F²)`. -/
noncomputable def coordinateConormalY (Y : ℂ → Fin 3 → ℝ) (z : ℂ) : Fin 3 → ℝ :=
  (Real.sqrt (coordinateGram Y z))⁻¹ • ((fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z 1) • fderiv ℝ Y z I-
    (fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z I) • fderiv ℝ Y z 1)

/-- Directional derivatives of a coordinate tangent field are second derivatives. -/
theorem planePartial_coordinate_tangent {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (h : DifferentiableAt ℝ (fderiv ℝ Y) z) (v e : ℂ) :
    planePartial v (fun w => fderiv ℝ Y w e) z=fderiv ℝ (fderiv ℝ Y) z v e := by
  unfold planePartial
  rw [fderiv_clm_apply h (differentiableAt_const e)]
  simp

theorem planePartial_cross {f g : ℂ → Fin 3 → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    planePartial v (fun w => f w ⨯₃ g w) z=f z ⨯₃ planePartial v g z+planePartial v f z ⨯₃ g z :=
  planePartial_bilinear spatialCrossBilinear hf hg v

/-- The derivative of a dot product which is locally a known function. -/
theorem dot_partial_eq_of_eventually {V W : ℂ → Fin 3 → ℝ} {h : ℂ → ℝ} {z : ℂ}
    (hV : DifferentiableAt ℝ V z) (hW : DifferentiableAt ℝ W z)
    (eq : (fun w => V w ⬝ᵥ W w) =ᶠ[𝓝 z] h) (v : ℂ) :
    planePartial v V z ⬝ᵥ W z=planePartial v h z-V z ⬝ᵥ planePartial v W z := by
  have product := planePartial_dot hV hW v
  have same : planePartial v (fun w => V w ⬝ᵥ W w) z=planePartial v h z := by
    unfold planePartial
    rw [eq.fderiv_eq]
  linarith

/-- A vector orthogonal to two vectors and to their nonzero cross product vanishes. -/
theorem eq_zero_of_dot_frame {a b s : Fin 3 → ℝ} (nonzero : a ⨯₃ b≠0)
    (ha : s ⬝ᵥ a=0) (hb : s ⬝ᵥ b=0) (hn : s ⬝ᵥ (a ⨯₃ b)=0) : s=0 := by
  have cross : (a ⨯₃ b) ⨯₃ s=0 := by
    rw [cross_cross_eq_smul_sub_smul,dotProduct_comm a s,dotProduct_comm b s,ha,hb,
      zero_smul,zero_smul,sub_zero]
  have lagrange := cross_dot_cross (a ⨯₃ b) s (a ⨯₃ b) s
  rw [cross,zero_dotProduct,dotProduct_comm (a ⨯₃ b) s,hn,zero_mul,sub_zero] at lagrange
  have positive : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)≠0 := fun h => nonzero (dotProduct_self_eq_zero.mp h)
  have zero : s ⬝ᵥ s=0 := by
    rcases mul_eq_zero.mp lagrange.symm with h|h
    · exact absurd h positive
    · exact h
  exact dotProduct_self_eq_zero.mp zero

/-- The six inner products of the conormals with the tangent frame. -/
theorem conormal_frame_identities {a b : Fin 3 → ℝ}
    (positive : 0< (a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2) :
    let D := Real.sqrt ((a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2)
    let cx := D⁻¹ • ((b ⬝ᵥ b) • a-(a ⬝ᵥ b) • b)
    let cy := D⁻¹ • ((a ⬝ᵥ a) • b-(a ⬝ᵥ b) • a)
    cx ⬝ᵥ a=D ∧ cy ⬝ᵥ a=0 ∧ cx ⬝ᵥ b=0 ∧ cy ⬝ᵥ b=D ∧
      cx ⬝ᵥ (a ⨯₃ b)=0 ∧ cy ⬝ᵥ (a ⨯₃ b)=0 := by
  intro D cx cy
  have square : D^2=(a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2 := Real.sq_sqrt positive.le
  have nonzero : D≠0 := (Real.sqrt_pos.mpr positive).ne'
  have ba : b ⬝ᵥ a=a ⬝ᵥ b := dotProduct_comm b a
  have keyA : ((b ⬝ᵥ b) • a-(a ⬝ᵥ b) • b) ⬝ᵥ a=D^2 := by
    rw [square,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,ba]
    ring
  have keyB : ((a ⬝ᵥ a) • b-(a ⬝ᵥ b) • a) ⬝ᵥ b=D^2 := by
    rw [square,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (D⁻¹ • ((b ⬝ᵥ b) • a-(a ⬝ᵥ b) • b)) ⬝ᵥ a=D
    rw [smul_dotProduct,keyA,smul_eq_mul]
    field_simp
  · simp only [cy,smul_dotProduct,sub_dotProduct,smul_eq_mul,ba]
    ring
  · simp only [cx,smul_dotProduct,sub_dotProduct,smul_eq_mul]
    ring
  · change (D⁻¹ • ((a ⬝ᵥ a) • b-(a ⬝ᵥ b) • a)) ⬝ᵥ b=D
    rw [smul_dotProduct,keyB,smul_eq_mul]
    field_simp
  · simp only [cx,smul_dotProduct,sub_dotProduct,smul_eq_mul,dot_self_cross,dot_cross_self,
      mul_zero,sub_zero]
  · simp only [cy,smul_dotProduct,sub_dotProduct,smul_eq_mul,dot_self_cross,dot_cross_self,
      mul_zero,sub_zero]

/-- Two scalar triple product rearrangements against the oriented normal. -/
theorem triple_against_normal_left (a b x : Fin 3 → ℝ) :
    a ⬝ᵥ (x ⨯₃ b)=-(x ⬝ᵥ (a ⨯₃ b)) := by
  rw [triple_product_permutation a x b,←cross_anticomm a b,dotProduct_neg]

theorem triple_against_normal_right (a b x : Fin 3 → ℝ) :
    b ⬝ᵥ (a ⨯₃ x)=-(x ⬝ᵥ (a ⨯₃ b)) := by
  rw [triple_product_permutation b a x,triple_against_normal_left]

theorem dot_contDiffOn {f g : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (fun w => f w ⬝ᵥ g w) Ω := by
  have sum : ContDiffOn ℝ ∞ (fun w => ∑ i,f w i*g w i) Ω :=
    ContDiffOn.sum fun i _ => (contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i)
  exact sum

/-- The Gram determinant, its square root and the two conormals are smooth
where the parametrization is smooth and regular. -/
theorem coordinate_conormal_contDiffOn {Y : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ Y Ω) (regular : ∀ z∈Ω,0< coordinateGram Y z) :
    ContDiffOn ℝ ∞ (fun w => Real.sqrt (coordinateGram Y w)) Ω ∧
      ContDiffOn ℝ ∞ (coordinateConormalX Y) Ω ∧ ContDiffOn ℝ ∞ (coordinateConormalY Y) Ω := by
  have derivSmooth : ContDiffOn ℝ ∞ (fderiv ℝ Y) Ω :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen openΩ).mp smooth).2
  have smoothA : ContDiffOn ℝ ∞ (fun w => fderiv ℝ Y w 1) Ω := derivSmooth.clm_apply contDiffOn_const
  have smoothB : ContDiffOn ℝ ∞ (fun w => fderiv ℝ Y w I) Ω := derivSmooth.clm_apply contDiffOn_const
  have aa := dot_contDiffOn smoothA smoothA
  have bb := dot_contDiffOn smoothB smoothB
  have ab := dot_contDiffOn smoothA smoothB
  have gram : ContDiffOn ℝ ∞ (coordinateGram Y) Ω := (aa.mul bb).sub (ab.pow 2)
  have root : ContDiffOn ℝ ∞ (fun w => Real.sqrt (coordinateGram Y w)) Ω :=
    gram.sqrt fun w hw => (regular w hw).ne'
  have inverse : ContDiffOn ℝ ∞ (fun w => (Real.sqrt (coordinateGram Y w))⁻¹) Ω :=
    root.inv fun w hw => (Real.sqrt_pos.mpr (regular w hw)).ne'
  exact ⟨root,inverse.smul ((bb.smul smoothA).sub (ab.smul smoothB)),
    inverse.smul ((aa.smul smoothB).sub (ab.smul smoothA))⟩

/-- The pointwise algebra behind the vanishing of the conormal divergence:
given the derivative relations obtained by differentiating the conormal
frame identities, zero mean curvature forces the divergence to vanish. -/
theorem conormal_divergence_algebra {a b h11 h12 h22 SX SY : Fin 3 → ℝ} {dD1 dDI : ℝ}
    (positive : 0< (a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2) :
    let D := Real.sqrt ((a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2)
    let cx := D⁻¹ • ((b ⬝ᵥ b) • a-(a ⬝ᵥ b) • b)
    let cy := D⁻¹ • ((a ⬝ᵥ a) • b-(a ⬝ᵥ b) • a)
    SX ⬝ᵥ a=dD1-cx ⬝ᵥ h11 → SY ⬝ᵥ a=0-cy ⬝ᵥ h12 →
    SX ⬝ᵥ b=0-cx ⬝ᵥ h12 → SY ⬝ᵥ b=dDI-cy ⬝ᵥ h22 →
    SX ⬝ᵥ (a ⨯₃ b)=0-cx ⬝ᵥ (a ⨯₃ h12+h11 ⨯₃ b) →
    SY ⬝ᵥ (a ⨯₃ b)=0-cy ⬝ᵥ (a ⨯₃ h22+h12 ⨯₃ b) →
    dD1=(1/(2*D))*((a ⬝ᵥ a)*(b ⬝ᵥ h12+h12 ⬝ᵥ b)+(b ⬝ᵥ b)*(a ⬝ᵥ h11+h11 ⬝ᵥ a)-
      2*(a ⬝ᵥ b)*(a ⬝ᵥ h12+h11 ⬝ᵥ b)) →
    dDI=(1/(2*D))*((a ⬝ᵥ a)*(b ⬝ᵥ h22+h22 ⬝ᵥ b)+(b ⬝ᵥ b)*(a ⬝ᵥ h12+h12 ⬝ᵥ a)-
      2*(a ⬝ᵥ b)*(a ⬝ᵥ h22+h12 ⬝ᵥ b)) →
    (b ⬝ᵥ b)*(h11 ⬝ᵥ unitCrossNormal a b)-2*(a ⬝ᵥ b)*(h12 ⬝ᵥ unitCrossNormal a b)+
      (a ⬝ᵥ a)*(h22 ⬝ᵥ unitCrossNormal a b)=0 →
    SX+SY=0 := by
  intro D cx cy x1 y1 x2 y2 x3 y3 d1 dI mean
  have Dpos : 0< D := Real.sqrt_pos.mpr positive
  have nonzeroD : D≠0 := Dpos.ne'
  have gramCross : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)=(a ⬝ᵥ a)*(b ⬝ᵥ b)-(a ⬝ᵥ b)^2 := by
    rw [cross_dot_cross,dotProduct_comm b a]
    ring
  have crossPositive : 0< (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := gramCross ▸ positive
  have nonzeroCross : a ⨯₃ b≠0 := by
    intro h
    rw [h,zero_dotProduct] at crossPositive
    exact lt_irrefl _ crossPositive
  have ba : b ⬝ᵥ a=a ⬝ᵥ b := dotProduct_comm b a
  have c11a : h11 ⬝ᵥ a=a ⬝ᵥ h11 := dotProduct_comm h11 a
  have c11b : h11 ⬝ᵥ b=b ⬝ᵥ h11 := dotProduct_comm h11 b
  have c12a : h12 ⬝ᵥ a=a ⬝ᵥ h12 := dotProduct_comm h12 a
  have c12b : h12 ⬝ᵥ b=b ⬝ᵥ h12 := dotProduct_comm h12 b
  have c22a : h22 ⬝ᵥ a=a ⬝ᵥ h22 := dotProduct_comm h22 a
  have c22b : h22 ⬝ᵥ b=b ⬝ᵥ h22 := dotProduct_comm h22 b
  apply eq_zero_of_dot_frame nonzeroCross
  · rw [add_dotProduct,x1,y1,d1]
    simp only [cx,cy,smul_dotProduct,sub_dotProduct,smul_eq_mul,c11a,c11b,c12b]
    field_simp
    ring
  · rw [add_dotProduct,x2,y2,dI]
    simp only [cx,cy,smul_dotProduct,sub_dotProduct,smul_eq_mul,c12a,c12b,c22b]
    field_simp
    ring
  · have normal : unitCrossNormal a b=(Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹ • (a ⨯₃ b) := rfl
    have rootPos : 0< Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) := Real.sqrt_pos.mpr crossPositive
    rw [normal] at mean
    simp only [dotProduct_smul,smul_eq_mul] at mean
    have core : (b ⬝ᵥ b)*(h11 ⬝ᵥ (a ⨯₃ b))-2*(a ⬝ᵥ b)*(h12 ⬝ᵥ (a ⨯₃ b))+
        (a ⬝ᵥ a)*(h22 ⬝ᵥ (a ⨯₃ b))=0 := by
      have scaled : (Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹*((b ⬝ᵥ b)*(h11 ⬝ᵥ (a ⨯₃ b))-
          2*(a ⬝ᵥ b)*(h12 ⬝ᵥ (a ⨯₃ b))+(a ⬝ᵥ a)*(h22 ⬝ᵥ (a ⨯₃ b)))=0 := by
        rw [←mean]
        ring
      rcases mul_eq_zero.mp scaled with h|h
      · exact absurd h (inv_ne_zero rootPos.ne')
      · exact h
    rw [add_dotProduct,x3,y3]
    simp only [cx,cy,dotProduct_add,smul_dotProduct,sub_dotProduct,smul_eq_mul,
      dot_self_cross,dot_cross_self,triple_against_normal_left a b h11,
      triple_against_normal_right a b h12,triple_against_normal_right a b h22,
      triple_against_normal_left a b h12]
    have expand : D⁻¹*((b ⬝ᵥ b)*(h11 ⬝ᵥ (a ⨯₃ b))-2*(a ⬝ᵥ b)*(h12 ⬝ᵥ (a ⨯₃ b))+
        (a ⬝ᵥ a)*(h22 ⬝ᵥ (a ⨯₃ b)))=0 := by rw [core,mul_zero]
    linear_combination expand

/-- At a regular point of zero mean curvature the coordinate divergence of
the conormal pair vanishes. -/
theorem coordinate_conormal_divergence_free {Y : ℂ → Fin 3 → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ Y Ω)
    (regular : ∀ z∈Ω,0< coordinateGram Y z) {z : ℂ} (hz : z∈Ω)
    (minimal : coordinateMeanCurvature Y z=0) :
    planePartial 1 (coordinateConormalX Y) z+planePartial I (coordinateConormalY Y) z=0 := by
  have nhds : Ω ∈ 𝓝 z := openΩ.mem_nhds hz
  have smoothAt : ContDiffAt ℝ ∞ Y z := smooth.contDiffAt nhds
  have derivSmooth : ContDiffOn ℝ ∞ (fderiv ℝ Y) Ω :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen openΩ).mp smooth).2
  have diff2 : DifferentiableAt ℝ (fderiv ℝ Y) z :=
    (derivSmooth.contDiffAt nhds).differentiableAt (by simp)
  have smoothA : ContDiffOn ℝ ∞ (fun w => fderiv ℝ Y w 1) Ω := derivSmooth.clm_apply contDiffOn_const
  have smoothB : ContDiffOn ℝ ∞ (fun w => fderiv ℝ Y w I) Ω := derivSmooth.clm_apply contDiffOn_const
  have diffA : DifferentiableAt ℝ (fun w => fderiv ℝ Y w 1) z :=
    (smoothA.contDiffAt nhds).differentiableAt (by simp)
  have diffB : DifferentiableAt ℝ (fun w => fderiv ℝ Y w I) z :=
    (smoothB.contDiffAt nhds).differentiableAt (by simp)
  obtain ⟨smoothD,smoothX,smoothY⟩ := coordinate_conormal_contDiffOn openΩ smooth regular
  have diffX : DifferentiableAt ℝ (coordinateConormalX Y) z :=
    (smoothX.contDiffAt nhds).differentiableAt (by simp)
  have diffY : DifferentiableAt ℝ (coordinateConormalY Y) z :=
    (smoothY.contDiffAt nhds).differentiableAt (by simp)
  have dA (v : ℂ) : planePartial v (fun w => fderiv ℝ Y w 1) z=fderiv ℝ (fderiv ℝ Y) z v 1 :=
    planePartial_coordinate_tangent diff2 v 1
  have dB (v : ℂ) : planePartial v (fun w => fderiv ℝ Y w I) z=fderiv ℝ (fderiv ℝ Y) z v I :=
    planePartial_coordinate_tangent diff2 v I
  have symmetric : fderiv ℝ (fderiv ℝ Y) z I 1=fderiv ℝ (fderiv ℝ Y) z 1 I :=
    (smoothAt.isSymmSndFDerivAt (by simp)) I 1
  have eventual (w : ℂ) (hw : w∈Ω) :=
    conormal_frame_identities (a := fderiv ℝ Y w 1) (b := fderiv ℝ Y w I) (regular w hw)
  have eXA : (fun w => coordinateConormalX Y w ⬝ᵥ fderiv ℝ Y w 1) =ᶠ[𝓝 z]
      (fun w => Real.sqrt (coordinateGram Y w)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).1
  have eYA : (fun w => coordinateConormalY Y w ⬝ᵥ fderiv ℝ Y w 1) =ᶠ[𝓝 z]
      (fun _ => (0:ℝ)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).2.1
  have eXB : (fun w => coordinateConormalX Y w ⬝ᵥ fderiv ℝ Y w I) =ᶠ[𝓝 z]
      (fun _ => (0:ℝ)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).2.2.1
  have eYB : (fun w => coordinateConormalY Y w ⬝ᵥ fderiv ℝ Y w I) =ᶠ[𝓝 z]
      (fun w => Real.sqrt (coordinateGram Y w)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).2.2.2.1
  have eXN : (fun w => coordinateConormalX Y w ⬝ᵥ (fderiv ℝ Y w 1 ⨯₃ fderiv ℝ Y w I)) =ᶠ[𝓝 z]
      (fun _ => (0:ℝ)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).2.2.2.2.1
  have eYN : (fun w => coordinateConormalY Y w ⬝ᵥ (fderiv ℝ Y w 1 ⨯₃ fderiv ℝ Y w I)) =ᶠ[𝓝 z]
      (fun _ => (0:ℝ)) := by
    filter_upwards [nhds] with w hw
    exact (eventual w hw).2.2.2.2.2
  have diffN : DifferentiableAt ℝ (fun w => fderiv ℝ Y w 1 ⨯₃ fderiv ℝ Y w I) z :=
    (spatialCrossBilinear.hasFDerivAt_of_bilinear diffA.hasFDerivAt diffB.hasFDerivAt).differentiableAt
  have constZero (v : ℂ) : planePartial v (fun _ : ℂ => (0:ℝ)) z=0 := by
    simp [planePartial]
  have diffAA : DifferentiableAt ℝ (fun w => fderiv ℝ Y w 1 ⬝ᵥ fderiv ℝ Y w 1) z :=
    (spatialDotBilinear.hasFDerivAt_of_bilinear diffA.hasFDerivAt diffA.hasFDerivAt).differentiableAt
  have diffBB : DifferentiableAt ℝ (fun w => fderiv ℝ Y w I ⬝ᵥ fderiv ℝ Y w I) z :=
    (spatialDotBilinear.hasFDerivAt_of_bilinear diffB.hasFDerivAt diffB.hasFDerivAt).differentiableAt
  have diffAB : DifferentiableAt ℝ (fun w => fderiv ℝ Y w 1 ⬝ᵥ fderiv ℝ Y w I) z :=
    (spatialDotBilinear.hasFDerivAt_of_bilinear diffA.hasFDerivAt diffB.hasFDerivAt).differentiableAt
  have gramHas : HasFDerivAt (coordinateGram Y) _ z :=
    (diffAA.hasFDerivAt.mul diffBB.hasFDerivAt).sub (diffAB.hasFDerivAt.pow 2)
  have rootHas := gramHas.sqrt (regular z hz).ne'
  have dD (v : ℂ) : planePartial v (fun w => Real.sqrt (coordinateGram Y w)) z=
      (1/(2*Real.sqrt (coordinateGram Y z)))*
        ((fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z 1)*
          planePartial v (fun w => fderiv ℝ Y w I ⬝ᵥ fderiv ℝ Y w I) z+
        (fderiv ℝ Y z I ⬝ᵥ fderiv ℝ Y z I)*
          planePartial v (fun w => fderiv ℝ Y w 1 ⬝ᵥ fderiv ℝ Y w 1) z-
        2*(fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z I)*
          planePartial v (fun w => fderiv ℝ Y w 1 ⬝ᵥ fderiv ℝ Y w I) z) := by
    unfold planePartial
    rw [rootHas.fderiv]
    simp only [_root_.smul_apply,_root_.sub_apply,_root_.add_apply,smul_eq_mul,nsmul_eq_mul]
    norm_num
  have pAA (v : ℂ) := planePartial_dot diffA diffA v
  have pBB (v : ℂ) := planePartial_dot diffB diffB v
  have pAB (v : ℂ) := planePartial_dot diffA diffB v
  have pN (v : ℂ) := planePartial_cross diffA diffB v
  have meanZero : (fderiv ℝ Y z I ⬝ᵥ fderiv ℝ Y z I)*
      (fderiv ℝ (fderiv ℝ Y) z 1 1 ⬝ᵥ unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I))-
      2*(fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z I)*
        (fderiv ℝ (fderiv ℝ Y) z 1 I ⬝ᵥ unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I))+
      (fderiv ℝ Y z 1 ⬝ᵥ fderiv ℝ Y z 1)*
        (fderiv ℝ (fderiv ℝ Y) z I I ⬝ᵥ unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I))=0 := by
    have denominator : 2*coordinateGram Y z≠0 := by
      have := regular z hz
      positivity
    unfold coordinateMeanCurvature at minimal
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at minimal
    exact (div_eq_zero_iff.mp minimal).resolve_right denominator
  apply conormal_divergence_algebra (regular z hz) (h11 := fderiv ℝ (fderiv ℝ Y) z 1 1)
    (h12 := fderiv ℝ (fderiv ℝ Y) z 1 I) (h22 := fderiv ℝ (fderiv ℝ Y) z I I)
    (dD1 := planePartial 1 (fun w => Real.sqrt (coordinateGram Y w)) z)
    (dDI := planePartial I (fun w => Real.sqrt (coordinateGram Y w)) z)
  · have h := dot_partial_eq_of_eventually diffX diffA eXA 1
    rw [dA] at h
    exact h
  · have h := dot_partial_eq_of_eventually diffY diffA eYA I
    rw [constZero,dA,symmetric] at h
    exact h
  · have h := dot_partial_eq_of_eventually diffX diffB eXB 1
    rw [constZero,dB] at h
    exact h
  · have h := dot_partial_eq_of_eventually diffY diffB eYB I
    rw [dB] at h
    exact h
  · have h := dot_partial_eq_of_eventually diffX diffN eXN 1
    rw [constZero,pN,dA,dB] at h
    exact h
  · have h := dot_partial_eq_of_eventually diffY diffN eYN I
    rw [constZero,pN,dA,dB,symmetric] at h
    exact h
  · rw [dD,pAA,pBB,pAB,dA,dB]
    rfl
  · rw [dD,pAA,pBB,pAB,dA,dB,symmetric]
    rfl
  · exact meanZero

/-- The first variation of area of a minimal parametrized surface vanishes:
for every smooth compactly supported variation field `W` supported in the
regular minimal set, `∫ ⟨∂ₓW,ν₁⟩+⟨∂ᵧW,ν₂⟩ = 0`. -/
theorem minimal_coordinate_first_variation {Y : ℂ → Fin 3 → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ Y Ω)
    (regular : ∀ z∈Ω,0< coordinateGram Y z)
    (minimal : ∀ z∈Ω,coordinateMeanCurvature Y z=0)
    {W : ℂ → Fin 3 → ℝ} (smoothW : ContDiff ℝ ∞ W) (compactW : HasCompactSupport W)
    (supportW : tsupport W ⊆ Ω) :
    (∫ z,fderiv ℝ W z 1 ⬝ᵥ coordinateConormalX Y z+fderiv ℝ W z I ⬝ᵥ coordinateConormalY Y z)=0 := by
  obtain ⟨_,smoothX,smoothY⟩ := coordinate_conormal_contDiffOn openΩ smooth regular
  have zeroW (z : ℂ) (hz : z∉tsupport W) : W z=0 := image_eq_zero_of_notMem_tsupport hz
  have zeroDW (z : ℂ) (hz : z∉tsupport W) : fderiv ℝ W z=0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
  let Φ₁ : ℂ → ℝ := fun z => W z ⬝ᵥ coordinateConormalX Y z
  let Φ₂ : ℂ → ℝ := fun z => W z ⬝ᵥ coordinateConormalY Y z
  have smooth₁ : ContDiff ℝ ∞ Φ₁ :=
    contDiff_of_contDiffOn_of_zero_off openΩ (isClosed_tsupport W) supportW
      (dot_contDiffOn smoothW.contDiffOn smoothX) (fun z hz => by simp [Φ₁,zeroW z hz])
  have smooth₂ : ContDiff ℝ ∞ Φ₂ :=
    contDiff_of_contDiffOn_of_zero_off openΩ (isClosed_tsupport W) supportW
      (dot_contDiffOn smoothW.contDiffOn smoothY) (fun z hz => by simp [Φ₂,zeroW z hz])
  have compact₁ : HasCompactSupport Φ₁ :=
    HasCompactSupport.intro compactW (fun z hz => by simp [Φ₁,zeroW z hz])
  have compact₂ : HasCompactSupport Φ₂ :=
    HasCompactSupport.intro compactW (fun z hz => by simp [Φ₂,zeroW z hz])
  have zero₁ := planar_compact_directional_derivative_integral_zero smooth₁ compact₁ 1
  have zero₂ := planar_compact_directional_derivative_integral_zero smooth₂ compact₂ I
  have integrable₁ : Integrable (fun z => fderiv ℝ Φ₁ z 1) :=
    ((smooth₁.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (compact₁.fderiv_apply ℝ 1)
  have integrable₂ : Integrable (fun z => fderiv ℝ Φ₂ z I) :=
    ((smooth₂.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (compact₂.fderiv_apply ℝ I)
  have pointwise (z : ℂ) : fderiv ℝ W z 1 ⬝ᵥ coordinateConormalX Y z+
      fderiv ℝ W z I ⬝ᵥ coordinateConormalY Y z=fderiv ℝ Φ₁ z 1+fderiv ℝ Φ₂ z I := by
    by_cases hz : z∈Ω
    · have nhds : Ω ∈ 𝓝 z := openΩ.mem_nhds hz
      have diffW : DifferentiableAt ℝ W z := smoothW.differentiable (by simp) z
      have diffX : DifferentiableAt ℝ (coordinateConormalX Y) z :=
        (smoothX.contDiffAt nhds).differentiableAt (by simp)
      have diffY : DifferentiableAt ℝ (coordinateConormalY Y) z :=
        (smoothY.contDiffAt nhds).differentiableAt (by simp)
      have first := planePartial_dot diffW diffX 1
      have second := planePartial_dot diffW diffY I
      have divergence := coordinate_conormal_divergence_free openΩ smooth regular hz (minimal z hz)
      unfold planePartial at first second divergence
      change fderiv ℝ Φ₁ z 1=_ at first
      change fderiv ℝ Φ₂ z I=_ at second
      rw [first,second]
      have split : W z ⬝ᵥ fderiv ℝ (coordinateConormalX Y) z 1+
          W z ⬝ᵥ fderiv ℝ (coordinateConormalY Y) z I=0 := by
        rw [←dotProduct_add,divergence,dotProduct_zero]
      linarith
    · have hz' : z∉tsupport W := fun h => hz (supportW h)
      have germ₁ : Φ₁ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hz'] with y hy
        simp [Φ₁,zeroW y hy]
      have germ₂ : Φ₂ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hz'] with y hy
        simp [Φ₂,zeroW y hy]
      have d₁ : fderiv ℝ Φ₁ z=0 := by simpa using germ₁.fderiv_eq
      have d₂ : fderiv ℝ Φ₂ z=0 := by simpa using germ₂.fderiv_eq
      rw [d₁,d₂,zeroDW z hz']
      simp
  calc (∫ z,fderiv ℝ W z 1 ⬝ᵥ coordinateConormalX Y z+fderiv ℝ W z I ⬝ᵥ coordinateConormalY Y z)
      =∫ z,fderiv ℝ Φ₁ z 1+fderiv ℝ Φ₂ z I := by
        apply integral_congr_ae
        filter_upwards with z
        exact pointwise z
    _=0 := by rw [integral_add integrable₁ integrable₂,zero₁,zero₂,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planePartial_coordinate_tangent
#print axioms TwoAxisHelicoid.eq_zero_of_dot_frame
#print axioms TwoAxisHelicoid.conormal_frame_identities
#print axioms TwoAxisHelicoid.coordinate_conormal_contDiffOn
#print axioms TwoAxisHelicoid.conormal_divergence_algebra
#print axioms TwoAxisHelicoid.coordinate_conormal_divergence_free
#print axioms TwoAxisHelicoid.minimal_coordinate_first_variation
