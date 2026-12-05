import TwoAxisHelicoid.PaperActualPositiveAndNegativeMaterialAxisTailsHaveConstantConjugateHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

/-- Away from the origin on the entire scaled axis, every actual original
sample has conjugate axial height uniformly converging to zero. The
unscaled companion can have different constants on the two tails. -/
theorem original_end_axial_conjugate_vanishes_uniformly_on_every_scaled_axis_away_from_zero
    (s:PaperSurface){K:Set s.carrier}(core:IsCompact K)(Y R:s.carrier→Fin 3→ℝ)
    (law:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    (m:E3)(unit:‖m‖=1)(axis:∀u:ℝ,u • m∈s.image)
    {ι:Type*}{l:Filter ι}{a:ι→ℝ}(pos:∀i,0<a i)(shr:Tendsto a l (𝓝 0)){δ ε:ℝ}(dp:0<δ)(ep:0<ε):
    ∀ᶠ i in l,∀u:ℝ,δ≤|u|→∀w:s.carrier,a i • coordinateToEuclidean (s.position w)=u • m→
      |inner ℝ m (a i • coordinateToEuclidean (Y w))|<ε:=by
  obtain ⟨γ,_,sp,B,_,hp,hn,plus,minus⟩:=genuine_physical_axis_lifts_and_both_true_end_conjugate_tails_are_constant s core Y R law m unit axis
  let C:=max |hp| |hn|
  have l1:Tendsto (fun i=>a i*B) l (𝓝 0):=by simpa only [zero_mul] using shr.mul_const B
  have l2:Tendsto (fun i=>a i*C) l (𝓝 0):=by simpa only [zero_mul] using shr.mul_const C
  filter_upwards [l1.eventually_lt_const dp,l2.eventually_lt_const ep] with i big tiny u far w eq
  let v:=u/a i
  have av:a i*v=u:=by dsimp [v];field_simp [(pos i).ne']
  have vg:B < |v|:=by
    dsimp only [v];rw [abs_div,abs_of_pos (pos i),lt_div_iff₀ (pos i)]
    linarith only [big,far]
  have Xeq:coordinateToEuclidean (s.position w)=coordinateToEuclidean (s.position (γ v)):=by
    apply smul_right_injective E3 (pos i).ne'
    change a i • coordinateToEuclidean (s.position w)=a i • coordinateToEuclidean (s.position (γ v))
    rw [eq,sp,smul_smul,av]
  have real:w=γ v:=s.closedEmbedding.injective (surfaceCartesianEquiv.symm.injective Xeq)
  have bound:|inner ℝ m (coordinateToEuclidean (Y w))|≤C:=by
    rw [real]
    rcases le_or_gt 0 v with vp|vn
    · rw [abs_of_nonneg vp] at vg
      rw [plus _ vg];exact le_max_left _ _
    · rw [abs_of_neg vn] at vg
      rw [minus _ (by linarith only [vg])];exact le_max_right _ _
  rw [real_inner_smul_right,abs_mul,abs_of_pos (pos i)]
  exact (mul_le_mul_of_nonneg_left bound (pos i).le).trans_lt tiny
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_end_axial_conjugate_vanishes_uniformly_on_every_scaled_axis_away_from_zero

