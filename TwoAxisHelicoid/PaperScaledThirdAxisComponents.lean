import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

/-- On scaled surfaces, the same third-axis symmetry pairs distinct disk
components in every exterior third-axis ball, with core bound scaled by a. -/
theorem scaled_third_axis_balls_have_disjoint_rotated_components
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position) :
    let X:=coordinateToEuclidean ∘ s.position
    ∃ (D:ℝ) (J:s.carrier ≃ₜ s.carrier),0<D ∧ (∀ p,X (J p)=halfTurnY_E3 (X p)) ∧
      ∀ a:ℝ,0<a → ∀ t r:ℝ,a*D+r≤|t| →
        let V:=(fun p=>a • X p) ⁻¹' ball (coordinateToEuclidean ![0,t,0]) r
        ∀ p∈V,J p∈V ∧ Disjoint (connectedComponentIn V p) (connectedComponentIn V (J p)) := by
  intro X
  obtain ⟨D,J,dp,_,act,pairs⟩:=raw_third_axis_exterior_ball_paired_disks s horizontal vertical
  refine ⟨D,J,dp,act,?_⟩
  intro a ap t r far V
  let c:=coordinateToEuclidean ![0,t/a,0]
  have center:a • c=coordinateToEuclidean ![0,t,0]:=by
    rw [←map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [smul_eq_mul,ap.ne',mul_div_cancel₀]
  have eq(v:s.carrier):dist (a • X v) (coordinateToEuclidean ![0,t,0])=a*dist (X v) c:=by
    rw [←center,dist_smul₀,Real.norm_eq_abs,abs_of_pos ap]
  have sets:V=X ⁻¹' ball c (r/a):=by
    ext q
    change dist (a • X q) (coordinateToEuclidean ![0,t,0])<r ↔ dist (X q) c<r/a
    rw [eq,lt_div_iff₀ ap,mul_comm]
  have room:D+r/a≤|t/a|:=by
    rw [abs_div,abs_of_pos ap]
    apply (le_div_iff₀ ap).mpr
    rw [add_mul,div_mul_cancel₀ _ ap.ne']
    linarith only [far,show D*a=a*D by ring]
  rw [sets]
  intro p hp
  obtain ⟨distEq,_,disj,_,_⟩:=pairs (t/a) (r/a) room p hp
  exact ⟨by change dist (X (J p)) c<r/a;rw [distEq];exact hp,disj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_third_axis_balls_have_disjoint_rotated_components
