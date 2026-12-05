import TwoAxisHelicoid.PaperOuterGaussTrapsEntireOriginalBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal RealInnerProductSpace
/-- In each bounded ambient ball, the oscillation of clipped height tends
uniformly to zero on every extrinsic connected component. -/
theorem outer_gauss_collapses_clipped_height_on_all_ambient_ball_components
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (a:ℕ→ℝ)(ap:∀i,0<a i){n:E3}(unit:‖n‖=1):
    let X:=coordinateToEuclidean ∘ s.position
    (∀K:Set E3,IsCompact K→(∀x∈K,1≤ inner ℝ x n)→∀ε>0,∀ᶠ i:ℕ in atTop,∀q:s.carrier,
       a i • X q∈K→‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε)→
    ∀A ε:ℝ,0<ε→∀ᶠ i:ℕ in atTop,∀p q:s.carrier,let Y:=fun w=>a i • X w
      q∈connectedComponentIn (Y ⁻¹' ball 0 A) p→
        |max (inner ℝ (Y q) n) 1-max (inner ℝ (Y p) n) 1|<ε:=by
  intro X all A ε ep
  have e:0<ε/2:=half_pos ep
  have clamp(x y:ℝ):|max x 1-max y 1|≤|x-y|:=by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (lipschitzWith_sup_right (1:ℝ)).dist_le_mul x y
  filter_upwards [outer_material_gauss_controls_all_points_of_ambient_ball_components s normal a ap unit all A (ε/2) ε e ep] with i applies p q Y qv
  let U:=Y ⁻¹' ball 0 A
  let h:=fun w:s.carrier=>inner ℝ (Y w) n
  have pv:p∈connectedComponentIn U p:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qv⟩)
  have pin:‖Y p‖<A:=mem_ball_zero_iff.mp (connectedComponentIn_subset U p pv)
  have qin:‖Y q‖<A:=mem_ball_zero_iff.mp (connectedComponentIn_subset U p qv)
  by_cases hp:1+ε/2≤h p
  · exact (clamp _ _).trans_lt ((applies p pin hp).2 q qv).1
  by_cases hq:1+ε/2≤h q
  · have pback:p∈connectedComponentIn U q:=(connectedComponentIn_eq (show q∈connectedComponentIn U p from qv)) ▸ pv
    have v:|h p-h q|<ε:=((applies q qin hq).2 p pback).1
    rw [abs_sub_comm] at v
    exact (clamp _ _).trans_lt v
  change |max (h q) 1-max (h p) 1|<ε
  have lq:max (h q) 1<1+ε/2:=max_lt (not_le.mp hq) (by linarith)
  have lp:max (h p) 1<1+ε/2:=max_lt (not_le.mp hp) (by linarith)
  exact abs_lt.mpr ⟨by linarith only [le_max_right (h q) 1,lp,ep],by linarith only [le_max_right (h p) 1,lq,ep]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.outer_gauss_collapses_clipped_height_on_all_ambient_ball_components
