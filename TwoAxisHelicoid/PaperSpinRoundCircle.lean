import TwoAxisHelicoid.PaperSpinSmoothDiskParity
import Mathlib.MeasureTheory.Integral.CircleIntegral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology Metric
open scoped Topology ContDiff Manifold
def spinRoundCircleMap (r:ℝ) : C(OrientationCircle,ℂ) :=
  ⟨fun q=>(r:ℂ)*((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero q:Circle):ℂ),
    continuous_const.mul (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous)⟩

theorem spinRoundCircleMap_param (r:ℝ) (x:ℝ) : spinRoundCircleMap r (x:OrientationCircle)=circleMap 0 r (2*Real.pi*x) := by
  simp [spinRoundCircleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,circleMap]

theorem spinRoundCircleMap_properties (r:ℝ) (rp:0<r) :
    Function.Injective (spinRoundCircleMap r) ∧ range (spinRoundCircleMap r)=sphere (0:ℂ) r ∧
    ContDiff ℝ ∞ (fun t:ℝ=>spinRoundCircleMap r (t:OrientationCircle)) ∧
    ∀ t:ℝ,deriv (fun x:ℝ=>spinRoundCircleMap r (x:OrientationCircle)) t≠0 := by
  let A:=AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
  have nr : (r:ℂ)≠0 := ofReal_ne_zero.mpr rp.ne'
  have inj : Function.Injective (spinRoundCircleMap r) := by
    intro i j h
    apply A.injective
    apply Subtype.ext
    exact mul_left_cancel₀ nr h
  have circle (q:OrientationCircle) : ‖spinRoundCircleMap r q‖=r := by
    change ‖(r:ℂ)*(A q:ℂ)‖=r
    simp [abs_of_pos rp]
  have onto : range (spinRoundCircleMap r)=sphere (0:ℂ) r := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      simpa only [mem_sphere,dist_zero_right] using circle q
    · intro hz
      have normz : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
      have unit : z/r∈sphere (0:ℂ) 1 := by simp [normz,abs_of_pos rp,rp.ne']
      obtain ⟨q,hq⟩ := A.surjective (⟨z/r,unit⟩:Circle)
      refine ⟨q,?_⟩
      change (r:ℂ)*(A q:ℂ)=z
      rw [hq]
      change (r:ℂ)*(z/r)=z
      field_simp
  have wt : (fun x:ℝ=>spinRoundCircleMap r (x:OrientationCircle))=circleMap 0 r ∘ (fun x:ℝ=>2*Real.pi*x) :=
    funext (spinRoundCircleMap_param r)
  refine ⟨inj,onto,?_,?_⟩
  · rw [wt]
    exact (contDiff_circleMap ..).comp (contDiff_const.mul contDiff_id)
  · intro t
    rw [wt]
    have lin : HasDerivAt (fun x:ℝ=>2*Real.pi*x) (2*Real.pi) t := by simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
    have dc := (differentiable_circleMap 0 r _).hasDerivAt.scomp t lin
    rw [dc.deriv]
    exact smul_ne_zero Real.two_pi_pos.ne' (deriv_circleMap_ne_zero rp.ne')
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinRoundCircleMap_properties
