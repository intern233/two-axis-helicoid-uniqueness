import TwoAxisHelicoid.LoopLinkingPolygon
import TwoAxisHelicoid.PlaneDerivativeOrientation
import TwoAxisHelicoid.FinitePlaneWinding
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
The meridian of an edge: local winding `±1` of the polygon field.

At an interior point `y` of the closing edge `[p k, p (k+1)]` of a closed
polygon, away from the other edges, the field `loopLinkingField` vanishes and
is differentiable (`loop_linking_field_edge_derivative`). Writing the full
product as `r · A` with `r` the edge factor, `r(y) = 0`, the derivative is
`w ↦ Dr(w) A(y)` projected to the plane of `1` and `a₀(y)`. The imaginary part
of `Dr(w)` is the cross product of the edge vector with `w`, and the
derivative of the identity `R a₀ = a₀ R` shows that `Dr(w) A(y)` commutes with
`a₀(y)`; so the derivative kills exactly the edge direction. Hence along any
surface crossing the edge transversally the field has a nondegenerate
Jacobian, and its local winding is `±1`
(`loop_linking_field_transverse_winding`, via
`hasFDerivAt_positive_local_orientation` / `..._negative_...` of
PlaneDerivativeOrientation).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Quaternion Set Metric Filter Topology Complex
open scoped Topology

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The real part of a quaternion as a continuous linear functional. -/
def loopLinkingRe : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem loopLinkingRe_apply (q : ℍ[ℝ]) : loopLinkingRe q=q.re := rfl

theorem loop_linking_coe_eq_smul (t : ℝ) : ((t : ℝ) : ℍ[ℝ])=t • (1:ℍ[ℝ]) := by
  rw [← coe_mul_eq_smul,mul_one]

theorem loop_linking_pure_sub_hasFDerivAt (P y : 𝔼) :
    HasFDerivAt (fun x : 𝔼 => loopLinkingPure (P-x)) (-loopLinkingPure) y := by
  have h := loopLinkingPure.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub P)
  have e : loopLinkingPure.comp (-ContinuousLinearMap.id ℝ 𝔼)= -loopLinkingPure :=
    ContinuousLinearMap.ext fun w => by simp
  rw [e] at h
  exact h

/-- The edge factor is differentiable off the two vertices; only the shape
of its imaginary part matters below. -/
theorem loop_linking_factor_hasFDerivAt {P P' y : 𝔼} (hP : P≠y) (hP' : P'≠y) :
    ∃ N : 𝔼 →L[ℝ] ℝ,HasFDerivAt
      (fun x => loopLinkingFactor (loopLinkingPure (P-x)) (loopLinkingPure (P'-x)))
      (N.smulRight (1:ℍ[ℝ])-(loopLinkingPure (P'-y) • (-loopLinkingPure)+
        MulOpposite.op (loopLinkingPure (P-y)) • (-loopLinkingPure))) y := by
  have hu := loop_linking_pure_sub_hasFDerivAt P y
  have hv := loop_linking_pure_sub_hasFDerivAt P' y
  have nu : DifferentiableAt ℝ (fun x => ‖loopLinkingPure (P-x)‖) y :=
    DifferentiableAt.norm ℝ hu.differentiableAt (loop_linking_pure_ne_zero (sub_ne_zero.mpr hP))
  have nv : DifferentiableAt ℝ (fun x => ‖loopLinkingPure (P'-x)‖) y :=
    DifferentiableAt.norm ℝ hv.differentiableAt (loop_linking_pure_ne_zero (sub_ne_zero.mpr hP'))
  have hn := nu.hasFDerivAt.fun_mul nv.hasFDerivAt
  refine ⟨‖loopLinkingPure (P-y)‖ • fderiv ℝ (fun x => ‖loopLinkingPure (P'-x)‖) y+
    ‖loopLinkingPure (P'-y)‖ • fderiv ℝ (fun x => ‖loopLinkingPure (P-x)‖) y,?_⟩
  have hc := hn.smul_const (1:ℍ[ℝ])
  have hm := hv.fun_mul' hu
  have := hc.sub hm
  convert this using 1
  funext x
  simp only [loopLinkingFactor,loop_linking_coe_eq_smul,Pi.sub_apply]

theorem loop_linking_chain_differentiableAt (p : ℕ → 𝔼) {y : 𝔼} :
    ∀ j : ℕ,(∀ i≤j,p i≠y) → DifferentiableAt ℝ (fun x => loopLinkingChain p x j) y
  | 0,_ => differentiableAt_const _
  | j+1,h => by
    obtain ⟨N,hN⟩ := loop_linking_factor_hasFDerivAt (h j (Nat.le_succ j)) (h (j+1) le_rfl)
    have ih := loop_linking_chain_differentiableAt p j (fun i hi => h i (hi.trans (Nat.le_succ j)))
    exact (hN.fun_mul' ih.hasFDerivAt).differentiableAt

/-- Vanishing cross product with a nonzero vector forces proportionality. -/
theorem loop_linking_parallel_of_cross {d w : 𝔼} (hd : d≠0)
    (h1 : d 1*w 2-d 2*w 1=0) (h2 : d 2*w 0-d 0*w 2=0) (h3 : d 0*w 1-d 1*w 0=0) :
    ∃ t : ℝ,w=t • d := by
  have hS : 0<d 0^2+d 1^2+d 2^2 := by
    rcases eq_or_lt_of_le (by positivity : (0:ℝ)≤d 0^2+d 1^2+d 2^2) with e|e
    · exfalso
      apply hd
      have d0 : d 0=0 := by nlinarith [sq_nonneg (d 0),sq_nonneg (d 1),sq_nonneg (d 2)]
      have d1 : d 1=0 := by nlinarith [sq_nonneg (d 0),sq_nonneg (d 1),sq_nonneg (d 2)]
      have d2 : d 2=0 := by nlinarith [sq_nonneg (d 0),sq_nonneg (d 1),sq_nonneg (d 2)]
      ext i
      fin_cases i
      · simpa only [Fin.reduceFinMk,PiLp.zero_apply] using d0
      · simpa only [Fin.reduceFinMk,PiLp.zero_apply] using d1
      · simpa only [Fin.reduceFinMk,PiLp.zero_apply] using d2
    · exact e
  have e0 : w 0*(d 0^2+d 1^2+d 2^2)=(d 0*w 0+d 1*w 1+d 2*w 2)*d 0 := by
    linear_combination (-(d 1))*h3+(d 2)*h2
  have e1 : w 1*(d 0^2+d 1^2+d 2^2)=(d 0*w 0+d 1*w 1+d 2*w 2)*d 1 := by
    linear_combination (d 0)*h3+(-(d 2))*h1
  have e2 : w 2*(d 0^2+d 1^2+d 2^2)=(d 0*w 0+d 1*w 1+d 2*w 2)*d 2 := by
    linear_combination (-(d 0))*h2+(d 1)*h1
  refine ⟨(d 0*w 0+d 1*w 1+d 2*w 2)/(d 0^2+d 1^2+d 2^2),?_⟩
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply,smul_eq_mul,Fin.reduceFinMk]
    rw [div_mul_eq_mul_div,eq_div_iff hS.ne']
    exact e0
  · simp only [PiLp.smul_apply,smul_eq_mul,Fin.reduceFinMk]
    rw [div_mul_eq_mul_div,eq_div_iff hS.ne']
    exact e1
  · simp only [PiLp.smul_apply,smul_eq_mul,Fin.reduceFinMk]
    rw [div_mul_eq_mul_div,eq_div_iff hS.ne']
    exact e2

/-- At an interior point of the closing edge, off the other edges, the
polygon field vanishes and is differentiable, and its derivative kills only
the edge direction. -/
theorem loop_linking_field_edge_derivative {p : ℕ → 𝔼} {k : ℕ} (close : p (k+1)=p 0)
    {y : 𝔼} (hy : y∈openSegment ℝ (p k) (p (k+1))) (hd : p k≠p (k+1))
    (other : ∀ i<k,y∉segment ℝ (p i) (p (i+1))) :
    loopLinkingField p (k+1) y=0 ∧ ∃ L : 𝔼 →L[ℝ] ℂ,HasFDerivAt (loopLinkingField p (k+1)) L y ∧
      ∀ w,L w=0 → ∃ t : ℝ,w=t • (p (k+1)-p k) := by
  obtain ⟨a,b,ha,hb,hab,hy'⟩ := hy
  obtain rfl : a=1-b := by linarith
  have hu : p k-y=(-b) • (p (k+1)-p k) := by rw [← hy']; module
  have hv : p (k+1)-y=(1-b) • (p (k+1)-p k) := by rw [← hy']; module
  have hdne : p (k+1)-p k≠0 := sub_ne_zero.mpr hd.symm
  have hyk : p k≠y := fun e => by
    have h0 : p k-y=0 := sub_eq_zero.mpr e
    rw [hu] at h0
    exact smul_ne_zero (neg_ne_zero.mpr hb.ne') hdne h0
  have hyk1 : p (k+1)≠y := fun e => by
    have h0 : p (k+1)-y=0 := sub_eq_zero.mpr e
    rw [hv] at h0
    exact smul_ne_zero ha.ne' hdne h0
  have h0y : p 0≠y := close ▸ hyk1
  have vert : ∀ i≤k,p i≠y := fun i hi => by
    rcases lt_or_eq_of_le hi with hlt|rfl
    · exact fun e => other i hlt (by rw [← e]; exact left_mem_segment ℝ _ _)
    · exact hyk
  -- the edge factor vanishes at `y`
  set D := loopLinkingPure (p (k+1)-p k)
  have hD : D.re=0 := loopLinkingPure_re _
  have r0 : loopLinkingFactor (loopLinkingPure (p k-y)) (loopLinkingPure (p (k+1)-y))=0 := by
    rw [hu,hv,map_smul,map_smul,loopLinkingFactor,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_neg,abs_of_pos hb,abs_of_pos ha,smul_mul_smul_comm,
      loop_linking_pure_mul_self hD,smul_neg,smul_coe,sub_neg_eq_add,← coe_add]
    rw [show b*‖D‖*((1-b)*‖D‖)+(1-b)*(-b)*(‖D‖*‖D‖)=0 by ring,coe_zero]
  obtain ⟨N,hr⟩ := loop_linking_factor_hasFDerivAt hyk hyk1
  set Lr := N.smulRight (1:ℍ[ℝ])-(loopLinkingPure (p (k+1)-y) • (-loopLinkingPure)+
    MulOpposite.op (loopLinkingPure (p k-y)) • (-loopLinkingPure)) with hLr
  have hA := (loop_linking_chain_differentiableAt p k vert).hasFDerivAt
  set A := loopLinkingChain p y k
  have hA0 : A≠0 := loop_linking_chain_ne_zero p y k other
  have hR : HasFDerivAt (fun x => loopLinkingChain p x (k+1)) (MulOpposite.op A • Lr) y := by
    have h := hr.fun_mul' hA
    rw [r0,zero_smul,zero_add] at h
    exact h
  have R0 : loopLinkingChain p y (k+1)=0 := by rw [loopLinkingChain_succ,r0,zero_mul]
  have ha0 := loop_linking_pure_sub_hasFDerivAt (p 0) y
  have hRa := hR.fun_mul' ha0
  rw [R0,zero_smul,zero_add] at hRa
  have hre1 := loopLinkingRe.hasFDerivAt.comp y hR
  have hre2 := loopLinkingRe.hasFDerivAt.comp y hRa
  have hF := Complex.equivRealProdCLM.symm.hasFDerivAt.comp y (hre1.prodMk hre2.neg)
  refine ⟨by simp [loopLinkingField,R0],_,hF,?_⟩
  intro w hw
  -- the derivative of `R a₀ = a₀ R` near `y`
  have near : (fun x => loopLinkingChain p x (k+1)*loopLinkingPure (p 0-x))=ᶠ[𝓝 y]
      (fun x => loopLinkingPure (p 0-x)*loopLinkingChain p x (k+1)) := by
    have hopen : ∀ᶠ x in 𝓝 y,∀ i∈Finset.range (k+1),p i≠x :=
      (Filter.eventually_all_finset _).mpr fun i hi =>
        (eventually_ne_nhds (vert i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm).mono
          fun x hx => Ne.symm hx
    filter_upwards [hopen] with x hx
    exact loop_linking_chain_commute close (fun i hi => hx i (Finset.mem_range.mpr hi))
      (hx 0 (Finset.mem_range.mpr (Nat.succ_pos k)))
  have hRight := ha0.fun_mul' hR
  rw [R0,MulOpposite.op_zero,zero_smul,add_zero] at hRight
  have same := hRa.unique (hRight.congr_of_eventuallyEq near)
  have comm : (Lr w*A)*loopLinkingPure (p 0-y)=loopLinkingPure (p 0-y)*(Lr w*A) := by
    have := congrArg (fun L : 𝔼 →L[ℝ] ℍ[ℝ] => L w) same
    simpa using this
  have w1 : (Lr w*A).re=0 := by
    have := congrArg Complex.re hw
    simpa using this
  have w2 : ((Lr w*A)*loopLinkingPure (p 0-y)).re=0 := by
    have := congrArg Complex.im hw
    simp at this ⊢
    linarith
  have hz := loop_linking_commute_eq_zero (loopLinkingPure_re _)
    (loop_linking_pure_ne_zero (sub_ne_zero.mpr h0y)) comm w1 w2
  have hL0 : Lr w=0 := (mul_eq_zero.mp hz).resolve_right hA0
  have cI := congrArg (fun q : ℍ[ℝ] => q.imI) hL0
  have cJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hL0
  have cK := congrArg (fun q : ℍ[ℝ] => q.imK) hL0
  simp [hLr] at cI cJ cK
  apply loop_linking_parallel_of_cross hdne
  · simp only [PiLp.sub_apply]
    linear_combination cI
  · simp only [PiLp.sub_apply]
    linear_combination cJ
  · simp only [PiLp.sub_apply]
    linear_combination cK

/-- A real-linear self-map of the plane without kernel has nonzero
Jacobian. -/
theorem loop_linking_jacobian_ne_zero {L : ℂ →L[ℝ] ℂ} (h : ∀ ζ,L ζ=0 → ζ=0) :
    planeRealJacobian L≠0 := by
  intro hJ
  unfold planeRealJacobian at hJ
  have z1 : (⟨(L I).re,-(L 1).re⟩ : ℂ)=0 := h _ (by
    rw [real_linear_complex_expansion L]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.zero_re]
      ring
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.zero_im]
      linear_combination -hJ)
  have z2 : (⟨(L I).im,-(L 1).im⟩ : ℂ)=0 := h _ (by
    rw [real_linear_complex_expansion L]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.zero_re]
      linear_combination hJ
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.zero_im]
      ring)
  have a1 := congrArg Complex.im z1
  have a2 := congrArg Complex.im z2
  simp only [Complex.zero_im,neg_eq_zero] at a1 a2
  have l1 : L 1=0 := Complex.ext (by simpa using a1) (by simpa using a2)
  exact one_ne_zero (h 1 l1)

/-- A differentiable plane map vanishing at a point with injective
derivative has local winding `±1` there. -/
theorem loop_linking_local_orientation {F : ℂ → ℂ} {z₀ : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F L z₀) (hcont : Continuous F) (h0 : F z₀=0) (inj : ∀ ζ,L ζ=0 → ζ=0) :
    ∃ n : ℤ,(n=1 ∨ n= -1) ∧ HasLocalWinding (fun z => planeOrientationDirection (F z)) z₀ n := by
  have hJ := loop_linking_jacobian_ne_zero inj
  have hc : ∀ᶠ q in 𝓝 z₀,ContinuousAt F q := Filter.Eventually.of_forall fun q => hcont.continuousAt
  have e (r : ℝ) : planeOrientationProbe F z₀ r=
      fun a => planeOrientationDirection (F (z₀+r • orientationRay a)) :=
    funext fun a => by simp only [planeOrientationProbe,h0,sub_zero]
  rcases lt_or_gt_of_ne hJ with neg|pos
  · obtain ⟨R,hR,hdeg⟩ := hasFDerivAt_negative_local_orientation hF hc neg
    exact ⟨-1,Or.inr rfl,R,hR,fun r hr => by rw [← e r]; exact hdeg r hr⟩
  · obtain ⟨R,hR,hdeg⟩ := hasFDerivAt_positive_local_orientation hF hc pos
    exact ⟨1,Or.inl rfl,R,hR,fun r hr => by rw [← e r]; exact hdeg r hr⟩

/-- A surface crossing the closing edge transversally at an interior point,
off the other edges, sees the polygon field with local winding `±1`. -/
theorem loop_linking_field_transverse_winding {p : ℕ → 𝔼} {k : ℕ} (close : p (k+1)=p 0)
    (hd : p k≠p (k+1)) {S : ℂ → 𝔼} (hS : Continuous S) {z₀ : ℂ} {DS : ℂ →L[ℝ] 𝔼}
    (hDS : HasFDerivAt S DS z₀) (hy : S z₀∈openSegment ℝ (p k) (p (k+1)))
    (other : ∀ i<k,S z₀∉segment ℝ (p i) (p (i+1)))
    (transverse : ∀ ζ : ℂ,∀ t : ℝ,DS ζ=t • (p (k+1)-p k) → ζ=0) :
    ∃ n : ℤ,(n=1 ∨ n= -1) ∧
      HasLocalWinding (fun z => planeOrientationDirection (loopLinkingField p (k+1) (S z))) z₀ n := by
  obtain ⟨f0,L,hL,ker⟩ := loop_linking_field_edge_derivative close hy hd other
  exact loop_linking_local_orientation (F := fun z => loopLinkingField p (k+1) (S z))
    (hL.comp z₀ hDS) ((loop_linking_field_continuous p (k+1)).comp hS) f0
    (fun ζ hζ => by
      obtain ⟨t,ht⟩ := ker (DS ζ) hζ
      exact transverse ζ t ht)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.loop_linking_field_edge_derivative
#print axioms TwoAxisHelicoid.loop_linking_local_orientation
#print axioms TwoAxisHelicoid.loop_linking_field_transverse_winding
