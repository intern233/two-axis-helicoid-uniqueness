import TwoAxisHelicoid.PaperSomeArbitrarilyFarOriginalAnnuliHavePositiveThreeDimensionalWidthAgainstEveryMovingAffinePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The same actual annulus at arbitrarily large physical radii has width
comparable to its radius in every direction, including for freely translated
planes. Both annular radii are fixed multiples of the scale. -/
theorem arbitrarily_large_physical_annuli_of_every_unmarked_original_surface_escape_all_translated_planar_slabs_of_proportional_width
    (s:PaperSurface):
    let X:=coordinateToEuclidean ∘ s.position
    ∃δ>0,∀B:ℝ,∃R:ℝ,B<R ∧ 0<R ∧ ∀n:E3,‖n‖=1 → ∀c:ℝ,∃p:s.carrier,
      (Real.exp (-1)/2)*R<‖X p‖ ∧ ‖X p‖<(Real.exp 1+1)*R ∧ δ*R< |inner ℝ (X p) n-c|:=by
  intro X
  obtain ⟨a,ε,ap,sh,ep,wide⟩:=every_original_has_a_shrinking_scale_sequence_with_uniformly_positive_width_against_all_moving_affine_planes s
  refine ⟨ε/2,half_pos ep,?_⟩
  intro B
  let b:=max B 1
  have bp:0<b:=zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨i,wideI,late⟩:=(wide.and (sh.eventually_lt_const (one_div_pos.mpr bp))).exists
  let R:=1/a i
  have rp:0<R:=one_div_pos.mpr (ap i)
  have bR:b<R:=by
    apply (lt_div_iff₀ (ap i)).mpr
    simpa only [mul_comm b] using (lt_div_iff₀ bp).mp late
  refine ⟨R,(le_max_left _ _).trans_lt bR,rp,?_⟩
  intro n un c
  obtain ⟨p,q,inP,inQ,sep⟩:=wideI n un
  let band(z:s.carrier):= (Real.exp (-1)/2)*R<‖X z‖ ∧ ‖X z‖<(Real.exp 1+1)*R
  have measured(z:s.carrier)(h:Real.exp (-1)/2<‖a i • X z‖ ∧ ‖a i • X z‖<Real.exp 1+1):band z:=by
    rw [norm_smul,Real.norm_of_nonneg (ap i).le] at h
    dsimp only [band,R]
    rw [mul_one_div,mul_one_div,div_lt_iff₀ (ap i),lt_div_iff₀ (ap i),mul_comm ‖X z‖]
    exact h
  have gap:ε*R< |inner ℝ (X p) n-inner ℝ (X q) n|:=by
    change ε< |inner ℝ (a i • (X p-X q)) n| at sep
    rw [real_inner_smul_left,inner_sub_left,abs_mul,abs_of_pos (ap i)] at sep
    rw [show ε*R=ε/a i by dsimp [R];ring,div_lt_iff₀ (ap i),mul_comm]
    exact sep
  by_cases hp:(ε/2)*R< |inner ℝ (X p) n-c|
  · exact ⟨p,(measured p inP).1,(measured p inP).2,hp⟩
  · refine ⟨q,(measured q inQ).1,(measured q inQ).2,?_⟩
    have tri:=abs_sub_le (inner ℝ (X p) n) c (inner ℝ (X q) n)
    rw [abs_sub_comm c] at tri
    linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_large_physical_annuli_of_every_unmarked_original_surface_escape_all_translated_planar_slabs_of_proportional_width
