import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
import TwoAxisHelicoid.PaperPhysicalChartTransition
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem true_axial_rotation_fixes_exactly_its_own_line {m:E3}(axis:m=e1 ∨ m=e3)(y:E3):
    trueMaterialAxisHalfTurn m y=y ↔ y=inner ℝ y m • m:=by
  obtain ⟨hm,_,form,_,_⟩:=true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis
  constructor
  · intro fix
    have h:(2*inner ℝ y m) • m=y+y:=sub_eq_iff_eq_add.mp ((form y).symm.trans fix)
    have e:(2:ℝ) • y=(2:ℝ) • (inner ℝ y m • m):=by rw [smul_smul,h,two_smul]
    have v:=congrArg (fun z:E3=>(2:ℝ)⁻¹ • z) e
    simpa using v
  · intro eq
    calc
      trueMaterialAxisHalfTurn m y=trueMaterialAxisHalfTurn m (inner ℝ y m • m):=congrArg _ eq
      _=inner ℝ y m • m:=by rw [map_smul,hm]
      _=y:=eq.symm

/-- An immersed conformal disk has a point off the polar line: if its
entire image were fixed then its nonzero orthogonal tangent columns
would both be parallel to the given axis. -/
theorem true_axial_rotation_moves_a_regular_conformal_disk_point
    {m:E3}(axis:m=e1 ∨ m=e3)(W:ℂ→E3)(dw:DifferentiableAt ℝ W 0)
    (regular:Injective (fderiv ℝ W 0))
    (perp:inner ℝ (fderiv ℝ W 0 1) (fderiv ℝ W 0 I)=0):
    ∃z∈ball (0:ℂ) 1,trueMaterialAxisHalfTurn m (W z)≠W z:=by
  by_contra! all
  let H:=trueMaterialAxisHalfTurn m
  let T:=fderiv ℝ W 0
  have germ:H ∘ W=ᶠ[𝓝 (0:ℂ)] W:=Filter.eventually_of_mem (ball_mem_nhds _ (by norm_num : (0:ℝ)<1)) (fun z hz=>all z hz)
  have de:H.toContinuousLinearEquiv.toContinuousLinearMap.comp T=T:=
    (H.toContinuousLinearEquiv.hasFDerivAt.comp 0 dw.hasFDerivAt).unique (dw.hasFDerivAt.congr_of_eventuallyEq germ)
  have lin(v:ℂ):T v=inner ℝ (T v) m • m:=(true_axial_rotation_fixes_exactly_its_own_line axis _).mp (congrArg (fun B:ℂ→L[ℝ]E3=>B v) de)
  have one:T 1≠0:=fun eq=>one_ne_zero (regular (eq.trans (map_zero T).symm))
  have imag:T I≠0:=fun eq=>I_ne_zero (regular (eq.trans (map_zero T).symm))
  have a:inner ℝ (T 1) m≠0:=fun e=>one ((lin 1).trans (by rw [e,zero_smul]))
  have b:inner ℝ (T I) m≠0:=fun e=>imag ((lin I).trans (by rw [e,zero_smul]))
  have mm:inner ℝ m m=1:=by
    rcases axis with rfl|rfl
    · rw [inner_eq_dot]; norm_num [e1,dotProduct,Fin.sum_univ_three]
    · rw [inner_e3];rfl
  have hh:inner ℝ (inner ℝ (T 1) m • m) (inner ℝ (T I) m • m)=0:=(congrArg₂ (inner ℝ) (lin 1) (lin I)).symm.trans perp
  rw [real_inner_smul_left,real_inner_smul_right,mm,mul_one] at hh
  exact (mul_ne_zero a b) hh
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_axial_rotation_fixes_exactly_its_own_line
#print axioms TwoAxisHelicoid.Paper.true_axial_rotation_moves_a_regular_conformal_disk_point
