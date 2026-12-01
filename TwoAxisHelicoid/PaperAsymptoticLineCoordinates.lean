import TwoAxisHelicoid.PaperHelicoidRulings

/-! Lemma 3.8: the whole affine line is classified from positional
distance decay alone, without putting it inside a minimal surface. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Matrix
open scoped Topology RealInnerProductSpace
set_option maxHeartbeats 1700000

theorem dist_zero_approaches_coordinates {S T : Set E3} (hne : T.Nonempty)
    (h : DistTendsToZero S T) :
    ApproachesSetAtInfinity (coordinateToEuclidean ⁻¹' S) (coordinateToEuclidean ⁻¹' T) := by
  intro ε hε
  obtain ⟨R,hR⟩ := h ε hε
  refine ⟨R,?_⟩
  intro x hx hr
  obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff hne).mp (hR _ hx (hr.trans (norm_le_norm_coord x)))
  refine ⟨WithLp.ofLp y,hy,?_⟩
  calc dist x (WithLp.ofLp y)=‖x-WithLp.ofLp y‖ := dist_eq_norm _ _
    _ ≤ ‖coordinateToEuclidean (x-WithLp.ofLp y)‖ := norm_le_norm_coord _
    _ = dist (coordinateToEuclidean x) y := by rw [map_sub,dist_eq_norm];rfl
    _ < ε := hxy

theorem asymptotic_line_coordinate_classification {S : Set (Fin 3 → ℝ)} {α : ℝ}
    (hα : α≠0) (h : ApproachesSetAtInfinity S (range (axisRuledHelicoid I α 0)))
    (A V : Fin 3 → ℝ) (hv : V≠0) (line : ∀ r : ℝ,A+r • V∈S) :
    (A 0=0 ∧ A 1=0 ∧ V 0=0 ∧ V 1=0) ∨
      (V 2=0 ∧ ∃ k : ℝ,k≠0 ∧ V=k • ![Real.cos (α*A 2),Real.sin (α*A 2),0]) := by
  rcases line_approaching_helicoid_horizontal_or_vertical hα h A V line with hz | ⟨h0,h1⟩
  · right
    obtain ⟨v,n,unit,hn,vn⟩ := horizontal_unit_direction V hv hz
    have l (r : ℝ) : A+r • ![v.re,v.im,0]∈S := by
      convert line (r/n) using 1
      rw [vn,smul_smul,div_mul_cancel₀ r hn.ne']
    have direction := horizontal_line_tangent_to_ruling h A v unit l
    obtain ⟨s,hs,ds⟩ := same_span_ruling_vector unit (α*A 2) direction
    change (![Real.cos (α*A 2),Real.sin (α*A 2),0] : Fin 3 → ℝ)=s • ![v.re,v.im,0] at ds
    refine ⟨hz,n/s,div_ne_zero hn.ne' hs,?_⟩
    rw [vn,ds,smul_smul,div_mul_cancel₀ n hs]
  · left
    have h2 : V 2≠0 := by
      intro hh
      apply hv
      ext j
      fin_cases j <;> simp [h0,h1,hh]
    have full (z : ℝ) : (![A 0,A 1,z] : Fin 3 → ℝ)∈S := by
      convert line ((z-A 2)/V 2) using 1
      ext j
      fin_cases j <;> simp [h0,h1,div_mul_cancel₀ _ h2]
    obtain ⟨a0,a1⟩ := vertical_line_in_helicoid_end_is_central hα h (A 0) (A 1) full
    exact ⟨a0,a1,h0,h1⟩

theorem paper_asymptotic_line_classification {p : ℝ} (hp : p≠0)
    {ℓ : Set E3} {v : E3} (line : IsLineWithDirection ℓ v)
    (asymptote : DistTendsToZero ℓ (helicoidSurface p)) :
    ℓ=x3Axis ∨ ∃ h : ℝ,(∀ x∈ℓ,x 2=h) ∧ ∃ k : ℝ,k≠0 ∧
      v=k • coordinateToEuclidean ![Real.cos (h/p),Real.sin (h/p),0] := by
  obtain ⟨hv,A,hL⟩ := line
  have h := dist_zero_approaches_coordinates (range_nonempty (helicoidMap p)) asymptote
  change ApproachesSetAtInfinity (coordinateToEuclidean ⁻¹' ℓ) (coordinateToEuclidean ⁻¹' helicoidSurface p) at h
  rw [helicoid_preimage p hp] at h
  have l (r : ℝ) : WithLp.ofLp A+r • WithLp.ofLp v∈coordinateToEuclidean ⁻¹' ℓ := by
    change coordinateToEuclidean (WithLp.ofLp A+r • WithLp.ofLp v)∈ℓ
    rw [map_add,map_smul,coord_ofLp,coord_ofLp,hL]
    exact ⟨r,rfl⟩
  rcases asymptotic_line_coordinate_classification (inv_ne_zero hp) h
    (WithLp.ofLp A) (WithLp.ofLp v) (ofLp_ne_zero hv) l with ⟨a0,a1,v0,v1⟩ | ⟨v2,k,hk,dir⟩
  · left
    apply line_eq_of_subset ⟨hv,A,hL⟩
      (show IsLineWithDirection x3Axis e3 from ⟨by
        intro hh;have h:=congrArg (fun x : E3 => x 2) hh;norm_num [e3] at h,0,by
        change (range fun r : ℝ => coordinateToEuclidean ![0,0,r])=range (fun r : ℝ => (0:E3)+r • e3)
        apply congrArg Set.range
        funext r
        apply PiLp.ext
        intro j
        fin_cases j <;> simp [e3]⟩)
    rw [hL]
    rintro x ⟨r,rfl⟩
    apply (mem_x3Axis_iff _).mpr
    constructor <;> simp [a0,a1,v0,v1]
  · right
    refine ⟨A 2,?_,k,hk,?_⟩
    · rw [hL]
      rintro x ⟨r,rfl⟩
      change A 2+r*v 2=A 2
      change v 2=0 at v2
      rw [v2,mul_zero,add_zero]
    · have d:=congrArg coordinateToEuclidean dir
      simpa only [coord_ofLp,map_smul,div_eq_mul_inv,mul_comm] using d

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dist_zero_approaches_coordinates
#print axioms TwoAxisHelicoid.Paper.asymptotic_line_coordinate_classification
#print axioms TwoAxisHelicoid.Paper.paper_asymptotic_line_classification
