import TwoAxisHelicoid.PaperNormalRayPlaneCoordinates
import TwoAxisHelicoid.PlaneOrientationCircleDegree
import TwoAxisHelicoid.PlaneOrientationRay

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- A path in one of the contractible open half-planes carries a single
global lift of any continuous angular observable on that half-plane. -/
private theorem halfplane_loop_has_closed_angle {U : Set ℂ} (op : IsOpen U) (cv : Convex ℝ U)
    (g : ℂ → OrientationCircle) (cg : ContinuousOn g U)
    (w : unitInterval → ℂ) (cw : Continuous w) (inside : ∀ t, w t ∈ U) (closed : w 0 = w 1)
    (θ : unitInterval → ℝ) (ct : Continuous θ)
    (eq : ∀ t, (θ t : OrientationCircle) = g (w t)) : θ 0 = θ 1 := by
  let : ContractibleSpace U := cv.contractibleSpace ⟨w 0,inside 0⟩
  let : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  let G : C(U,OrientationCircle) := ⟨fun z => g z,cg.domRestrict⟩
  let v : unitInterval → U := fun t => ⟨w t,inside t⟩
  have mov : Continuous v := cw.subtype_mk _
  obtain ⟨b,hb⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) (G (v 0))
  obtain ⟨f,⟨_,lift⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts G (v 0) b hb
  obtain ⟨n,diff⟩ := orientationCircle_lifts_difference ct (f.continuous.comp mov)
    (fun t => (eq t).trans (congrFun lift (v t)).symm) 0
  have ends : v 0 = v 1 := Subtype.ext closed
  exact (diff 0).trans ((congrArg (fun z : U => f z+n) ends).trans (diff 1).symm)

/-- On an embedded open plane straightened along its normal axis, every
closed path avoiding the axis has zero winding under any continuous planar
projection whose zeros on the surface are exactly the axis points. -/
theorem straightened_leaf_closed_angle
    (X : ℂ → E3) (emb : Topology.IsEmbedding X) (m : E3)
    (axis : ∀ z : ℂ, X z ∈ range (fun t : ℝ => t • m) ↔ z.im=0)
    (P : E3 → ℂ) (cp : Continuous P)
    (ker : ∀ v, P v = 0 ↔ v ∈ range (fun t : ℝ => t • m))
    (γ : unitInterval → E3) (cg : Continuous γ) (inleaf : ∀ t, γ t ∈ range X)
    (away : ∀ t, P (γ t) ≠ 0) (closed : γ 0=γ 1)
    (θ : unitInterval → ℝ) (ct : Continuous θ)
    (eq : ∀ t, (θ t : OrientationCircle) = planeOrientationDirection (P (γ t))) : θ 0=θ 1 := by
  choose w right using inleaf
  have ran : X ∘ w = γ := funext right
  have cw : Continuous w := emb.continuous_iff.mpr (ran ▸ cg)
  have ends : w 0 = w 1 := emb.injective ((right 0).trans (closed.trans (right 1).symm))
  have nz (t : unitInterval) : (w t).im≠0 := fun z => away t ((right t) ▸ (ker _).mpr ((axis _).2 z))
  let g := fun z : ℂ => planeOrientationDirection (P (X z))
  have eq' (t : unitInterval) : (θ t : OrientationCircle) = g (w t) := by
    dsimp only [g]; rw [right]; exact eq t
  have c (z : ℂ) (n : z.im≠0) : ContinuousAt g z :=
    ((planeOrientationDirection_continuousAt (z := P (X z))
      (fun e => n ((axis z).1 ((ker (X z)).1 e)))).comp cp.continuousAt).comp emb.continuous.continuousAt
  by_cases all : ∀ t, 0 < (w t).im
  · exact halfplane_loop_has_closed_angle (isOpen_lt continuous_const continuous_im)
      (convex_halfSpace_im_gt 0) g (fun z hz => (c z (ne_of_gt hz)).continuousWithinAt) w cw all ends θ ct eq'
  push Not at all
  obtain ⟨t,nt⟩ := all
  have neg (s : unitInterval) : (w s).im < 0 := by
    by_contra! nn
    obtain ⟨u,_,zero⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ s)
      (continuous_im.comp cw).continuousOn (show (0:ℝ)∈Icc (w t).im (w s).im from ⟨nt,nn⟩)
    exact nz u zero
  exact halfplane_loop_has_closed_angle (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_im_lt 0) g (fun z hz => (c z (ne_of_lt hz)).continuousWithinAt) w cw neg ends θ ct eq'
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.straightened_leaf_closed_angle
