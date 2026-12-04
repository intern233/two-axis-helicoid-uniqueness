import TwoAxisHelicoid.PaperActualFiniteCollarMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

def halfspaceHorizontalRadiusSq (x:E3):ℝ:=(x 0)^2+(x 1)^2

/-- One function exhausts both the missing spatial point and horizontal
infinity in every bounded-height slice. Its two logarithmic expressions
are respectively the puncture barrier and the CKMR barrier. -/
def puncturedHalfspaceExhaustion (x:E3):ℝ:=
  max 0 (-Real.log ‖x‖)+max 0 (Real.log (max 1 (halfspaceHorizontalRadiusSq x))-2*(x 2)^2)

theorem horizontal_radius_sq_add_height (v:E3):halfspaceHorizontalRadiusSq v+(v 2)^2=‖v‖^2:=by
  rw [←real_inner_self_eq_norm_sq,inner_eq_dot,dotProduct,Fin.sum_univ_three]
  dsimp [halfspaceHorizontalRadiusSq]
  ring

theorem halfspace_exhaustion_nonnegative (x:E3):0≤puncturedHalfspaceExhaustion x:=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem halfspace_exhaustion_continuous_off_zero {M:Type*} [TopologicalSpace M] {X:M→E3}
    (c:Continuous X) (away:∀ p,X p≠0):Continuous (puncturedHalfspaceExhaustion ∘ X):=by
  have coord(j:Fin 3):Continuous (fun p=>(X p) j):=(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).continuous.comp c
  have cr:Continuous (halfspaceHorizontalRadiusSq ∘ X):=((coord 0).pow 2).add ((coord 1).pow 2)
  have pos(p:M):0 < max 1 (halfspaceHorizontalRadiusSq (X p)):=zero_lt_one.trans_le (le_max_left _ _)
  exact (continuous_const.max (c.norm.log (fun p=>norm_ne_zero_iff.mpr (away p))).neg).add
    (continuous_const.max (((continuous_const.max cr).log (fun p=>(pos p).ne')).sub (continuous_const.mul ((coord 2).pow 2))))

theorem punctured_halfspace_perturbed_height_sublevel_compact {M:Type*} [TopologicalSpace M] [T2Space M]
    {X:M→E3} (cx:Continuous X) (away:∀ p,X p≠0) (hn:∀ p,0≤X p 2)
    (properShell:∀ a>0,∀ b:ℝ,IsCompact {q|a≤‖X q‖ ∧ ‖X q‖≤b})
    {ε H:ℝ} (ep:0<ε):
    IsCompact {q|X q 2+ε*puncturedHalfspaceExhaustion (X q)≤H}:=by
  let B:=H/ε
  let K:={q|X q 2+ε*puncturedHalfspaceExhaustion (X q)≤H}
  have cc:Continuous (fun q=>X q 2+ε*puncturedHalfspaceExhaustion (X q)):=
    ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.comp cx).add (continuous_const.mul (halfspace_exhaustion_continuous_off_zero cx away))
  apply (properShell (Real.exp (-B)) (Real.exp_pos _) (Real.exp (B+2*H^2)+H^2+1)).of_isClosed_subset (isClosed_le cc continuous_const)
  intro q hq
  have h:X q 2+ε*puncturedHalfspaceExhaustion (X q)≤H:=hq
  have bh:puncturedHalfspaceExhaustion (X q)≤B:=(le_div_iff₀ ep).mpr (by linarith [hn q])
  have hle:X q 2≤H:=by linarith [mul_nonneg ep.le (halfspace_exhaustion_nonnegative (X q))]
  have hs:(X q 2)^2≤H^2:=sq_le_sq' (by linarith [hn q]) hle
  have lo: -Real.log ‖X q‖≤B:=(le_max_right _ _).trans ((le_add_of_nonneg_right (le_max_left (0:ℝ) _)).trans bh)
  have hi:Real.log (max 1 (halfspaceHorizontalRadiusSq (X q)))-2*(X q 2)^2≤B:=
    (le_max_right _ _).trans ((le_add_of_nonneg_left (le_max_left (0:ℝ) _)).trans bh)
  have np:0<‖X q‖:=norm_pos_iff.mpr (away q)
  have hp:0 < max 1 (halfspaceHorizontalRadiusSq (X q)):=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(Real.exp_le_exp.mpr (by linarith only [lo])).trans_eq (Real.exp_log np),?_⟩
  have u:halfspaceHorizontalRadiusSq (X q)≤Real.exp (B+2*H^2):=(le_max_right _ _).trans ((Real.log_le_iff_le_exp hp).mp (by linarith))
  nlinarith [horizontal_radius_sq_add_height (X q),sq_nonneg (‖X q‖-1)]

/-- Outside a single compact range of radii and below a fixed positive
height, the exhaustion agrees locally with one of its smooth barriers. -/
theorem halfspace_exhaustion_local_branches {M:Type*} [TopologicalSpace M]
    {X:M→E3} (cx:Continuous X) {H a b:ℝ} (al:a≤1) (bl:Real.exp (2*H^2+1)+H^2+2≤b)
    {q:M} (hn:0≤X q 2) (hh:X q 2<H) (outside:¬(a≤‖X q‖ ∧ ‖X q‖≤b)):
    ((puncturedHalfspaceExhaustion ∘ X)=ᶠ[𝓝 q] (fun w=> -Real.log ‖X w‖)) ∨
    (1<halfspaceHorizontalRadiusSq (X q) ∧ (puncturedHalfspaceExhaustion ∘ X)=ᶠ[𝓝 q]
      (fun w=>Real.log (halfspaceHorizontalRadiusSq (X w))-2*(X w 2)^2)) := by
  have coord(j:Fin 3):Continuous (fun p=>(X p) j):=(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).continuous.comp cx
  have cr:Continuous (halfspaceHorizontalRadiusSq ∘ X):=((coord 0).pow 2).add ((coord 1).pow 2)
  rcases lt_or_ge ‖X q‖ a with small|big
  · left
    filter_upwards [cx.norm.continuousAt.eventually (Iio_mem_nhds (small.trans_le al))] with w hw
    have low:halfspaceHorizontalRadiusSq (X w)≤1:=by nlinarith [horizontal_radius_sq_add_height (X w),sq_nonneg (X w 2),norm_nonneg (X w)]
    change max 0 (-Real.log ‖X w‖)+max 0 (Real.log (max 1 (halfspaceHorizontalRadiusSq (X w)))-2*(X w 2)^2)=_
    rw [max_eq_right (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hw.le)),max_eq_left low,Real.log_one,max_eq_left (by nlinarith [sq_nonneg (X w 2)] : 0-2*(X w 2)^2≤0),add_zero]
  · right
    have huge:b<‖X q‖:=lt_of_not_ge (fun h=>outside ⟨big,h⟩)
    have l:1<‖X q‖:=by nlinarith [Real.exp_pos (2*H^2+1),sq_nonneg H]
    have sub:(X q 2)^2≤H^2:=sq_le_sq' (by linarith) hh.le
    have lower:Real.exp (2*H^2+1)<halfspaceHorizontalRadiusSq (X q):=by
      nlinarith [horizontal_radius_sq_add_height (X q),mul_lt_mul_of_pos_left l (norm_pos_iff.mpr (norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans l))))]
    have op:1<halfspaceHorizontalRadiusSq (X q):=by
      exact (Real.one_lt_exp_iff.mpr (by positivity : 0<2*H^2+1)).trans lower
    refine ⟨op,?_⟩
    have logBound:= (Real.lt_log_iff_exp_lt (zero_lt_one.trans op)).mpr lower
    have pos:0<Real.log (halfspaceHorizontalRadiusSq (X q))-2*(X q 2)^2:=by linarith
    have c:ContinuousAt (fun w=>Real.log (halfspaceHorizontalRadiusSq (X w))-2*(X w 2)^2) q:=
      (cr.continuousAt.log (zero_lt_one.trans op).ne').sub (continuousAt_const.mul ((coord 2).continuousAt.pow 2))
    filter_upwards [cx.norm.continuousAt.eventually (Ioi_mem_nhds l), cr.continuousAt.eventually (Ioi_mem_nhds op),c.eventually (Ioi_mem_nhds pos)] with w hw hr hf
    change max 0 (-Real.log ‖X w‖)+max 0 (Real.log (max 1 (halfspaceHorizontalRadiusSq (X w)))-2*(X w 2)^2)=_
    change 1<halfspaceHorizontalRadiusSq (X w) at hr
    change 0<Real.log (halfspaceHorizontalRadiusSq (X w))-2*(X w 2)^2 at hf
    rw [max_eq_left (neg_nonpos.mpr (Real.log_nonneg hw.le)),max_eq_right hr.le,max_eq_right hf.le,zero_add]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_halfspace_perturbed_height_sublevel_compact
#print axioms TwoAxisHelicoid.Paper.halfspace_exhaustion_local_branches
