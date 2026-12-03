import TwoAxisHelicoid.PhysicalWeightedStripEscape
import TwoAxisHelicoid.StripRadiusLevelGraphs

namespace TwoAxisHelicoid
open Complex Filter Set Bornology Topology
open scoped Topology ComplexConjugate RealInnerProductSpace

/-- The two outward imaginary directions of the true height plane. -/
def stripOutwardDirection (i : Bool) : ℂ := if i then -I else I

noncomputable def stripHeightPoint (i : Bool) (x t : ℝ) : ℂ :=
  (x:ℂ)+(t:ℂ)*stripOutwardDirection i

theorem strip_height_point_parts (i : Bool) (x t : ℝ) :
    (stripHeightPoint i x t).re=x ∧ (stripHeightPoint i x t).im=if i then -t else t := by
  cases i <;> simp [stripHeightPoint,stripOutwardDirection,mul_re,mul_im]

/-- Construct the common physical cylinder on any height band whose
two boundary levels are outside the excluded height disk. The Gauss
integer is unrestricted. -/
theorem physical_strip_radius_levels {Y : ℂ → Fin 3 → ℝ} {R h : ℝ}
    (far : R<h) (hp : 0<h) (cont : ContinuousOn Y {z : ℂ | R<‖z‖})
    (m : ℤ) {c : ℂ} (realZero : c.re=0) (non : c≠0) {B : ℂ → ℂ}
    (cb : ContinuousAt B 0) (bn : B 0≠0)
    (forms : ∀ᶠ w in cobounded ℂ, HasFDerivAt Y
      (nullRealDerivative (weierstrassTriple (w^m*exp (c*w)*B w⁻¹) 1)) w) (floor : ℝ) :
    Nonempty (StripRadiusLevelGraphs (fun i x t => spatialGraphProjection 0 1 (Y (stripHeightPoint i x t))) (-h) h floor) := by
  let W (i : Bool) (x t : ℝ) := spatialGraphProjection 0 1 (Y (stripHeightPoint i x t))
  let K := Icc (-h) h
  have ni : c.im≠0 := fun e => non (Complex.ext realZero e)
  have dir (i : Bool) : (stripOutwardDirection i).im≠0 := by cases i <;> simp [stripOutwardDirection]
  have lim (i : Bool) (L : ℝ) : ∀ᶠ t : ℝ in atTop, ∀ x∈K,
      L<‖W i x t‖ ∧ 0 < inner ℝ (W i x t) (deriv (W i x) t) := by
    cases i
    · apply physical_weighted_strip_escape m (ρ:= -c.im) (neg_ne_zero.mpr ni) (v:=I) _ (by simp) (by simp) cb bn isCompact_Icc forms L
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,realZero]
    · apply physical_weighted_strip_escape m (ρ:=c.im) ni (v:= -I) _ (by simp) (by simp) cb bn isCompact_Icc forms L
      apply Complex.ext <;> simp [realZero]
  have both (L : ℝ) : ∀ᶠ t : ℝ in atTop, ∀ i x, x∈K →
      L<‖W i x t‖ ∧ 0 < inner ℝ (W i x t) (deriv (W i x) t) := by
    filter_upwards [lim false L,lim true L] with t hf ht i
    cases i
    · exact hf
    · exact ht
  have pt (i : Bool) : Continuous (Function.uncurry (stripHeightPoint i)) :=
    (continuous_ofReal.comp continuous_fst).add ((continuous_ofReal.comp continuous_snd).mul continuous_const)
  have outside (i : Bool) (x t : ℝ) (ht : max R 0<t) : R<‖stripHeightPoint i x t‖ := by
    have eq : |(stripHeightPoint i x t).im|=t := by
      rw [(strip_height_point_parts _ _ _).2]
      cases i <;> simp [abs_of_pos ((le_max_right R 0).trans_lt ht)]
    exact ((le_max_left R 0).trans_lt ht).trans_le (eq.ge.trans (abs_im_le_norm _))
  have capOutside (i : Bool) (x t : ℝ) (hx : x= -h ∨ x=h) : R<‖stripHeightPoint i x t‖ := by
    have e := abs_re_le_norm (stripHeightPoint i x t)
    rw [(strip_height_point_parts _ _ _).1] at e
    rcases hx with rfl|rfl <;> exact far.trans_le (by simpa only [abs_neg,abs_of_pos hp] using e)
  have diff (i : Bool) : ∀ᶠ t : ℝ in atTop, ∀ x : ℝ, DifferentiableAt ℝ (W i x) t := by
    filter_upwards [exterior_eventually_on_horizontal_strip (dir i) forms] with t d x
    have line : HasDerivAt (stripHeightPoint i x) (stripOutwardDirection i) t := by
      change HasDerivAt (fun u : ℝ => (x:ℂ)+(u:ℂ)*stripOutwardDirection i) (stripOutwardDirection i) t
      simpa using! ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const (stripOutwardDirection i)).const_add (x:ℂ)
    exact (spatialGraphProjection 0 1).differentiableAt.comp t ((d x).differentiableAt.comp t line.differentiableAt)
  apply strip_radius_level_graphs (neg_le_self hp.le) (lower:=floor)
  · filter_upwards [eventually_gt_atTop (max R 0)] with a ha i
    apply (spatialGraphProjection 0 1).continuous.continuousOn.comp (cont.comp (pt i).continuousOn _)
    · exact fun _ _ => Set.mem_univ _
    · exact fun p hp => outside i p.1 p.2 (ha.trans_le hp.2)
  · intro i x hx
    have line : Continuous (fun t : ℝ => stripHeightPoint i x t) := (pt i).comp (continuous_const.prodMk continuous_id)
    exact (spatialGraphProjection 0 1).continuous.comp (cont.comp_continuous line (fun t => capOutside i x t hx))
  · filter_upwards [diff false,diff true,both 0] with t d0 d1 p i x hx
    exact ⟨by cases i <;> first | exact d0 x | exact d1 x,(p i x hx).2⟩
  · intro L
    exact (both L).mono (fun _ h i x hx => (h i x hx).1)

end TwoAxisHelicoid
