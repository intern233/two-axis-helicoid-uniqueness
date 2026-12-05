import TwoAxisHelicoid.PaperInAnActualFirstCrossingZoomAllHigherPositiveCurvatureThresholdRadiiCollapseToTheUnitSphereExactlyWhenItsPositiveCapContainsAGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The absent-singularity branch opens a positive margin beyond the
base sphere. Every actual sheet in the whole resulting positive
half-annulus satisfies one uniform curvature bound. -/
theorem the_higher_exact_positive_original_crossings_are_ordered_and_their_first_radii_all_pinch_exactly_at_a_true_unit_cap_singularity_or_leave_a_whole_uniformly_regular_annulus_beyond_one
    (s:PaperSurface)(l:Ultrafilter ℕ)(a:ℕ→ℝ)(p:ℕ→s.carrier)(n:E3){γ:ℝ}(gp:0<γ)
    (z:ℕ→ℕ→s.carrier){H:ℕ→ℝ}(hp:∀j,0<H j)(order:Monotone H)(grow:Tendsto H atTop atTop):
    let X:=fun i (u:s.carrier)=>a i • coordinateToEuclidean (s.position u)
    let d:=fun i (u:s.carrier)=>dist (X i u) (X i (p i))
    let h:=fun i (u:s.carrier)=>inner ℝ (X i u-X i (p i)) n
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    let r:=fun j i=>d i (z j i)
    (∀j:ℕ,∀ᶠ i in (l:Filter ℕ),0<r j i ∧ γ*r j i≤h i (z j i) ∧ H j≤r j i*κ i (z j i) ∧
       ∀u:s.carrier,0≤h i u→d i u<r j i→d i u*κ i u<H j)→
    let T:=fun i=>r 0 i
    let Z:=fun i (u:s.carrier)=>(T i)⁻¹ • (X i u-X i (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a T (fun i=>X i (p i)) (l:Filter ℕ)
    (∀j k:ℕ,j≤k→∀ᶠ i in (l:Filter ℕ),r j i≤r k i) ∧
    ((∀j:ℕ,Tendsto (fun i=>r j i/T i) (l:Filter ℕ) (𝓝 1)) ↔ ∃x∈S,‖x‖=1 ∧ γ≤ inner ℝ x n) ∧
    ((¬∃x∈S,‖x‖=1 ∧ γ≤ inner ℝ x n)→
      ∃j:ℕ,∃ε>0,(∀k≥j,∀ᶠ i in (l:Filter ℕ),1+ε≤r k i/T i) ∧
        ∀ᶠ i in (l:Filter ℕ),∀u:s.carrier,0≤ inner ℝ (Z i u) n→1/2≤‖Z i u‖→‖Z i u‖<1+ε→T i*κ i u<2*H j) := by
  classical
  intro X d h κ r data T Z S
  have increasing(j k:ℕ)(le:j≤k):∀ᶠ i in (l:Filter ℕ),r j i≤r k i:=by
    filter_upwards [data j,data k] with i first second
    apply le_of_not_gt
    intro sm
    exact (order le).not_gt (second.2.2.1.trans_lt (first.2.2.2 _ ((mul_pos gp second.1).le.trans second.2.1) sm))
  have tp:∀ᶠ i in (l:Filter ℕ),0<T i:=(data 0).mono (fun _ f=>f.1)
  have size(i:ℕ)(pos:0<T i)(u:s.carrier):‖Z i u‖=d i u/T i:=by
    simp only [Z,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,d,dist_eq_norm,div_eq_inv_mul]
  have height(i:ℕ)(u:s.carrier):inner ℝ (Z i u) n=h i u/T i:=by simp only [Z,real_inner_smul_left,h,div_eq_inv_mul]
  have prod(i:ℕ)(pos:0<T i)(u:s.carrier):‖Z i u‖*(T i*κ i u)=d i u*κ i u:=by rw [size i pos];field_simp [pos.ne']
  have geometry(j:ℕ):∀ᶠ i in (l:Filter ℕ),1≤‖Z i (z j i)‖ ∧ H j≤‖Z i (z j i)‖*(T i*κ i (z j i)) ∧
      γ*‖Z i (z j i)‖≤ inner ℝ (Z i (z j i)) n ∧ ∀u:s.carrier,0≤ inner ℝ (Z i u) n→‖Z i u‖<‖Z i (z j i)‖→‖Z i u‖*(T i*κ i u)<H j:=by
    filter_upwards [tp,data j,increasing 0 j (Nat.zero_le j)] with i pos f above
    refine ⟨(size i pos _).symm ▸ (one_le_div pos).mpr above,(prod i pos _).symm ▸ f.2.2.1,?_,?_⟩
    · rw [size i pos,height,←mul_div_assoc,div_le_div_iff_of_pos_right pos];exact f.2.1
    · intro u side small
      rw [height] at side
      rw [size i pos,size i pos,div_lt_div_iff_of_pos_right pos] at small
      rw [prod i pos]
      exact f.2.2.2 u (by have ge:0*T i≤h i u:=(le_div_iff₀ pos).mp side;simpa only [zero_mul] using ge) small
  have pinch:= convergence_of_all_higher_positive_first_crossing_radii_to_one_is_equivalent_to_a_genuine_secondary_curvature_concentration_on_the_positive_unit_sphere_cap s l a T (fun i=>X i (p i)) n gp z hp grow geometry
  have iff: (∀j:ℕ,Tendsto (fun i=>r j i/T i) (l:Filter ℕ) (𝓝 1)) ↔ ∃x∈S,‖x‖=1 ∧ γ≤ inner ℝ x n:=by
    constructor
    · intro all
      exact pinch.mp (fun j=>(all j).congr' (tp.mono (fun i pos=>(size i pos (z j i)).symm)))
    · intro hit j
      exact (pinch.mpr hit j).congr' (tp.mono (fun i pos=>size i pos (z j i)))
  refine ⟨increasing,iff,?_⟩
  intro no
  have miss:=mt iff.mp no
  simp only [not_forall] at miss
  obtain ⟨j,fail⟩:=miss
  rw [Metric.tendsto_nhds] at fail
  push Not at fail
  obtain ⟨ε,ep,away⟩:=fail
  have gap:∀ᶠ i in (l:Filter ℕ),1+ε≤r j i/T i:=by
    filter_upwards [away,increasing 0 j (Nat.zero_le j),tp] with i dist above pos
    have ge:1≤r j i/T i:=(one_le_div pos).mpr above
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ge)] at dist
    linarith only [dist]
  refine ⟨j,ε,ep,?_,?_⟩
  · intro k jk
    filter_upwards [gap,increasing j k jk,tp] with i sep higher pos
    exact sep.trans ((div_le_div_iff_of_pos_right pos).mpr higher)
  · filter_upwards [gap,geometry j,tp] with i sep f pos u nonneg lower upper
    have small:‖Z i u‖<‖Z i (z j i)‖:=(upper.trans_le sep).trans_eq (size _ pos _).symm
    have cap:=f.2.2.2 u nonneg small
    have sign:0≤T i*κ i u:=mul_nonneg pos.le (surfaceCurvatureScale_nonnegative _ _)
    nlinarith only [cap,mul_le_mul_of_nonneg_right lower sign]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_higher_exact_positive_original_crossings_are_ordered_and_their_first_radii_all_pinch_exactly_at_a_true_unit_cap_singularity_or_leave_a_whole_uniformly_regular_annulus_beyond_one
