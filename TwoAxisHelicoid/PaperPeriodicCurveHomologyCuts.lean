import TwoAxisHelicoid.PaperGeometricTangentRescaling
import Mathlib.Analysis.Convex.PathConnected

/-! Cutting periodic curves and reconnecting four segments in genuine singular homology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable {X : Type} [TopologicalSpace X]

def affineCurveSegment (f : C(ℝ,X)) (a b : ℝ) := (Path.segment a b).map f.continuous
def affineCurveEdge (f : C(ℝ,X)) (a b : ℝ) := generalPathEdgeClass (affineCurveSegment f a b)

theorem affineCurveSegment_apply (f : C(ℝ,X)) (a b : ℝ) (t : unitInterval) :
    affineCurveSegment f a b t=f ((1-t.1)*a+t.1*b) := by
  change f (AffineMap.lineMap a b t.1)=_
  rw [AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul]

theorem affineCurveEdge_join (f : C(ℝ,X)) (a b c : ℝ) :
    affineCurveEdge f a c = affineCurveEdge f a b+affineCurveEdge f b c := by
  have h := (SimplyConnectedSpace.paths_homotopic (Path.segment a c) ((Path.segment a b).trans (Path.segment b c))).map f
  simp only [Path.map_trans] at h
  exact (generalPathEdgeClass_homotopic h).trans (generalPathEdgeClass_trans ..)

theorem affineCurveEdge_shift (f : C(ℝ,X)) (per : Function.Periodic f 1) (a b : ℝ) :
    affineCurveEdge f (a+1) (b+1)=affineCurveEdge f a b := by
  apply generalPathEdgeClass_congr_points
  intro t
  rw [affineCurveSegment_apply,affineCurveSegment_apply,show (1-t.1)*(a+1)+t.1*(b+1)=((1-t.1)*a+t.1*b)+1 by ring,per]

theorem affineCurveEdge_periodic_cut (f : C(ℝ,X)) (per : Function.Periodic f 1) (a b : ℝ) :
    affineCurveEdge f 0 1=affineCurveEdge f a b+affineCurveEdge f b (a+1) := by
  have shift := affineCurveEdge_shift f per 0 a
  rw [zero_add] at shift
  have h := (affineCurveEdge_join f 0 1 (a+1)).symm.trans (affineCurveEdge_join f 0 a (a+1))
  rw [shift] at h
  rw [←affineCurveEdge_join]
  calc
    affineCurveEdge f 0 1=affineCurveEdge f 0 1+affineCurveEdge f 0 a-affineCurveEdge f 0 a := by abel
    _ = _ := by rw [h]; abel

theorem generalPathEdgeClass_patch_four {a b c d : X} (old₁ : Path a b) (old₂ : Path c d)
    (new₁ : Path a d) (new₂ : Path c b) {S : Set X} (simpS : IsSimplyConnected S)
    (o₁ : range old₁⊆S) (o₂ : range old₂⊆S) (n₁ : range new₁⊆S) (n₂ : range new₂⊆S) :
    generalPathEdgeClass new₁+generalPathEdgeClass new₂=generalPathEdgeClass old₁+generalPathEdgeClass old₂ := by
  let _ := simpS.simplyConnectedSpace
  let comp := (old₁.trans new₂.symm).trans old₂
  have norm : range comp⊆S := by
    rw [show range comp=range old₁ ∪ range new₂ ∪ range old₂ by simp [comp,Path.trans_range,Path.symm_range]]
    exact union_subset (union_subset o₁ n₂) o₂
  let lift (p : Path a d) (h : range p⊆S) : Path (⟨a,n₁ ⟨0,new₁.source⟩⟩ : S) ⟨d,n₁ ⟨1,new₁.target⟩⟩ :=
    ⟨⟨fun t=>⟨p t,h ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  have hom : new₁.Homotopic comp :=
    (SimplyConnectedSpace.paths_homotopic (lift new₁ n₁) (lift comp norm)).map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X))
  have h := generalPathEdgeClass_homotopic hom
  simp only [comp,generalPathEdgeClass_trans,generalPathEdgeClass_symm] at h
  rw [h]; abel

/-- All exterior data are pointwise equalities of actual paths. All interior data are
containments in a simply connected subset. No homology equality is an input. -/
theorem affineCurveEdge_oriented_join (u v w : C(ℝ,X))
    (up : Function.Periodic u 1) (vp : Function.Periodic v 1) (wp : Function.Periodic w 1)
    (m p x₁ x₂ x₃ : ℝ) {S : Set X} (simpS : IsSimplyConnected S)
    (uout : ∀ t,affineCurveSegment w 0 x₁ t=affineCurveSegment u p (m+1) t)
    (vout : ∀ t,affineCurveSegment w x₂ x₃ t=affineCurveSegment v p (m+1) t)
    (uin : range (affineCurveSegment u m p)⊆S) (vin : range (affineCurveSegment v m p)⊆S)
    (first : range (affineCurveSegment w x₁ x₂)⊆S) (second : range (affineCurveSegment w x₃ 1)⊆S) :
    affineCurveEdge w 0 1=affineCurveEdge u 0 1+affineCurveEdge v 0 1 := by
  have tips {f g : C(ℝ,X)} {a b c d : ℝ} (h : ∀ t,affineCurveSegment f a b t=affineCurveSegment g c d t) :
      f a=g c ∧ f b=g d :=
    ⟨(affineCurveSegment f a b).source.symm.trans ((h 0).trans (affineCurveSegment g c d).source),
     (affineCurveSegment f a b).target.symm.trans ((h 1).trans (affineCurveSegment g c d).target)⟩
  obtain ⟨h₀,h₁⟩ := tips uout
  obtain ⟨h₂,h₃⟩ := tips vout
  have h₄ : w 1=u p := (by simpa only [zero_add] using wp 0 : w 1=w 0).trans h₀
  let s₁ := (affineCurveSegment w x₁ x₂).cast (h₁.trans (up m)).symm h₂.symm
  let s₂ := (affineCurveSegment w x₃ 1).cast (h₃.trans (vp m)).symm h₄.symm
  have h := generalPathEdgeClass_patch_four (affineCurveSegment u m p) (affineCurveSegment v m p) s₁ s₂ simpS uin vin first second
  have h₁' : generalPathEdgeClass s₁=affineCurveEdge w x₁ x₂ := generalPathEdgeClass_congr_points (fun _=>rfl)
  have h₂' : generalPathEdgeClass s₂=affineCurveEdge w x₃ 1 := generalPathEdgeClass_congr_points (fun _=>rfl)
  rw [h₁',h₂'] at h
  change affineCurveEdge w x₁ x₂+affineCurveEdge w x₃ 1=affineCurveEdge u m p+affineCurveEdge v m p at h
  rw [affineCurveEdge_periodic_cut u up m p,affineCurveEdge_periodic_cut v vp m p,
    affineCurveEdge_join w 0 x₁ 1,affineCurveEdge_join w x₁ x₂ 1,affineCurveEdge_join w x₂ x₃ 1]
  have hu : affineCurveEdge w 0 x₁=affineCurveEdge u p (m+1) := generalPathEdgeClass_congr_points uout
  have hv : affineCurveEdge w x₂ x₃=affineCurveEdge v p (m+1) := generalPathEdgeClass_congr_points vout
  rw [hu,hv]
  calc
    _ = (affineCurveEdge w x₁ x₂+affineCurveEdge w x₃ 1)+(affineCurveEdge u p (m+1)+affineCurveEdge v p (m+1)) := by abel
    _ = _ := by rw [h]; abel

def circleRealParameter (u : C(OrientationCircle,X)) : C(ℝ,X) :=
  ⟨fun t=>u (t : OrientationCircle),u.continuous.comp QuotientAddGroup.continuous_mk⟩

theorem circleRealParameter_periodic (u : C(OrientationCircle,X)) : Function.Periodic (circleRealParameter u) 1 :=
  fun t=>congrArg u (AddCircle.coe_add_period 1 t)

theorem geometricCircleHomologyClass_edge (u : C(OrientationCircle,X)) :
    (geometricSingularComplex X).homologyι 1 (geometricCircleHomologyClass u)=affineCurveEdge (circleRealParameter u) 0 1 := by
  rw [geometricCircleHomologyClass,generalLoopClass_opcycles]
  apply generalPathEdgeClass_congr_points
  intro t
  rw [affineCurveSegment_apply]
  simp [circleRealParameter,geometricOrientationCircleLoop]

end TwoAxisHelicoid.Paper
