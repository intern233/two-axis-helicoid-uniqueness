import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import Mathlib.Analysis.Convex.Segment
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Choose complex coordinates on the actual reference plane in which
an arbitrary nonconstant chord is directed along the positive real axis
with total real increment one. -/
theorem a_nonconstant_flat_physical_chord_has_normalized_complex_projection
    {u v m:E3}(different:u≠v)(unit:‖m‖=1)(same:inner ℝ u m=inner ℝ v m):
    ∃e:ℂ≃L[ℝ]ℂ, let P:=e.toContinuousLinearMap.comp (concentrationPlaneProjection unit)
      P (v-u)=1 ∧ P m=0 := by
  let Q:=concentrationPlaneProjection unit
  let W:=normalReferencePlane m
  have wm:v-u∈W:=(normalReferencePlane_mem _ _).mpr (by rw [inner_sub_left,same,sub_self])
  have nonzero:Q (v-u)≠0:=by
    intro eq
    let x:W:=⟨v-u,wm⟩
    let J:=normalReferencePlaneCoordinates unit
    change J.symm (W.orthogonalProjectionOnto (x:E3))=0 at eq
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self] at eq
    have x0:x=0:=J.symm.injective (eq.trans (map_zero J.symm).symm)
    exact different (sub_eq_zero.mp (congrArg Subtype.val x0)).symm
  let h:ℂˣ:=Units.mk0 (Q (v-u)) nonzero
  let e:ℂ≃L[ℝ]ℂ:=(ContinuousLinearEquiv.unitsEquivAut ℂ h⁻¹).restrictScalars ℝ
  refine ⟨e,?_,?_⟩
  · change Q (v-u)*(Q (v-u))⁻¹=1;exact mul_inv_cancel₀ nonzero
  · change e (Q m)=0;rw [(concentrationPlaneProjection_properties unit).2.1,map_zero]

/-- Both midpoint-to-endpoint segments are strictly signed except at
their common base, and every point before an endpoint lies in the open
original chord. Their physical complex projections are injective. -/
theorem an_oriented_physical_chord_has_two_injective_projected_arms_in_its_opposite_open_halfplanes
    (u v:E3)(P:E3→L[ℝ]ℂ)(step:P (v-u)=1):
    let y:=(1/2:ℝ) • (u+v)
    ∃β:Bool→C(unitInterval,E3),(∀k,β k 0=y) ∧ β false 1=u ∧ β true 1=v ∧
      (∀k t,β k t∈segment ℝ u v) ∧ (∀k(t:unitInterval),t<1→β k t∈openSegment ℝ u v) ∧
      (∀k,Injective (P ∘ β k)) ∧
      ∀k(t:unitInterval),0<t→0<(if k then (1:ℝ) else -1)*((P (β k t)).re-(P y).re) := by
  intro y
  let sgn(k:Bool):ℝ:=if k then 1 else -1
  let a(k:Bool)(t:unitInterval):ℝ:=(1+sgn k*(t:ℝ))/2
  let B(k:Bool)(t:unitInterval):E3:=(1-a k t) • u+a k t • v
  have continuousB (k:Bool):Continuous (B k):=by dsimp [B,a];fun_prop
  let β(k:Bool):C(unitInterval,E3):=⟨B k,continuousB k⟩
  have L: P v-P u=1:=by rwa [←map_sub]
  have gap:(P v).re-(P u).re=1:=congrArg Complex.re L
  have yr:(P y).re=(1/2:ℝ)*((P u).re+(P v).re):=by
    dsimp [y];rw [map_smul,map_add,Complex.smul_re,Complex.add_re];rfl
  have re(k:Bool)(t:unitInterval):(P (β k t)).re=(P y).re+sgn k*(t:ℝ)/2:=by
    change (P ((1-a k t) • u+a k t • v)).re=_
    rw [map_add,map_smul,map_smul,Complex.add_re,Complex.smul_re,Complex.smul_re,yr]
    change (1-a k t)*(P u).re+a k t*(P v).re=_
    dsimp only [a]
    nlinarith only [gap,congrArg (fun x:ℝ=>sgn k*(t:ℝ)*x) gap]
  have coeff(k:Bool)(t:unitInterval):(0≤a k t ∧ a k t≤1) ∧
      (t<1 → 0<a k t ∧ a k t<1):=by
    have low:=t.property.1;have high:=t.property.2
    cases k <;> dsimp [a,sgn] <;> constructor
    all_goals first | constructor <;> linarith | intro h;change (t:ℝ)<1 at h;constructor <;> linarith
  refine ⟨β,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k;change (1-a k 0) • u+a k 0 • v=y
    have half:a k 0=1/2:=by simp [a]
    rw [half,show (1:ℝ)-1/2=1/2 by ring,←smul_add]
  · change B false 1=u;norm_num [B,a,sgn]
  · change B true 1=v;norm_num [B,a,sgn]
  · intro k t;exact ⟨1-a k t,a k t,sub_nonneg.mpr (coeff k t).1.2,(coeff k t).1.1,sub_add_cancel _ _,rfl⟩
  · intro k t ht
    obtain ⟨lo,hi⟩:=(coeff k t).2 ht
    exact ⟨1-a k t,a k t,sub_pos.mpr hi,lo,sub_add_cancel _ _,rfl⟩
  · intro k t w eq
    have z:=congrArg Complex.re eq
    change (P (β k t)).re=(P (β k w)).re at z
    rw [re,re] at z
    apply Subtype.ext
    cases k <;> simp [sgn] at z <;> linarith
  · intro k t ht
    rw [re];change 0<sgn k*((P y).re+sgn k*(t:ℝ)/2-(P y).re)
    have tp:(0:ℝ)<t:=ht
    cases k <;> simp [sgn] <;> first | exact ht | linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonconstant_flat_physical_chord_has_normalized_complex_projection
#print axioms TwoAxisHelicoid.Paper.an_oriented_physical_chord_has_two_injective_projected_arms_in_its_opposite_open_halfplanes
