import TwoAxisHelicoid.PaperSpinPlanarThreeBoundaryDisks
import TwoAxisHelicoid.PaperSpinMorseLevelCircleParameters
import TwoAxisHelicoid.PaperSpinDiskCircle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Complex Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinQuartic_outer_circle {k:ℝ} (hk:1<k) :
    ∃u:SpinEmbeddedCircle ℂ, range u.curve.map={z | spinPlanarMorseHeight z=k*(k-1)} ∧
      ∀q, u.curve.map q=spinPlanarOuterDif hk (spinRoundCircleMap (Real.sqrt k) q) := by
  let c:PartialDiffeomorph Rp Rp ℂ ℂ ∞:=(spinPlanarOuterDif hk).symm.toPartialDiffeomorph
  obtain ⟨u,coord,full⟩:=spin_embedded_coordinate_circle c (Real.sqrt_pos.mpr (by linarith : 0<k)) (fun _ _=>trivial)
  have write (q:OrientationCircle):u.curve.map q=spinPlanarOuterDif hk (spinRoundCircleMap (Real.sqrt k) q):=by
    have eq:(spinPlanarOuterDif hk).symm (u.curve.map q)=spinRoundCircleMap (Real.sqrt k) q:=(coord q).2
    rw [←eq,Diffeomorph.apply_symm_apply]
  refine ⟨u,?_,write⟩
  ext z
  rw [full]
  let x:=(spinPlanarOuterDif hk).symm z
  have idz:spinPlanarOuterDif hk x=z:=(spinPlanarOuterDif hk).apply_symm_apply z
  have eq:=spinPlanarOuter_height hk x
  rw [idz] at eq
  have pos:0<x.im^2+k-1:=by linarith [sq_nonneg x.im]
  have iff0:spinPlanarMorseHeight z=k*(k-1) ↔ ‖x‖^2=k:=by
    constructor
    · intro h
      rw [h,sub_self,eq_comm,mul_eq_zero] at eq
      exact sub_eq_zero.mp (eq.resolve_left pos.ne')
    · intro h
      rw [h,sub_self,mul_zero] at eq
      exact sub_eq_zero.mp eq
  change (_ ∧ x∈sphere 0 (Real.sqrt k)) ↔ spinPlanarMorseHeight z=k*(k-1)
  rw [iff0,mem_sphere,dist_zero_right]
  have sqk:=Real.sq_sqrt (show 0≤k by linarith)
  constructor
  · intro ⟨_,eq⟩
    rw [eq,sqk]
  · intro eq
    exact ⟨trivial,(Real.sqrt_sq (norm_nonneg x)).symm.trans (congrArg Real.sqrt eq)⟩

theorem spinQuartic_inner_circle (b:Bool) {r:ℝ} (rp:0<r) (rs:r<1/2) :
    ∃u:SpinEmbeddedCircle ℂ, range u.curve.map={z | 0<spinMorseArmSign b*z.im ∧ spinPlanarMorseHeight z=r^2-1/4} ∧
      ∀q,u.curve.map q=spinPlanarInnerChart b (spinRoundCircleMap r q) := by
  let c:=(spinPlanarInnerChart b).symm
  obtain ⟨u,coord,full⟩:=spin_embedded_coordinate_circle c rp (fun z hz=>spinPlanarInner_disk_inside b rs (sphere_subset_closedBall hz))
  refine ⟨u,?_,fun q=>?_⟩
  · ext z
    rw [full]
    change (0<spinMorseArmSign b*z.im ∧ spinPlanarInnerRead b z∈sphere 0 r) ↔ _
    rw [mem_sphere,dist_zero_right]
    have eq:=spinPlanarInner_norm_height b z
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,by rw [n] at eq;linarith⟩
    · rintro ⟨h,n⟩
      refine ⟨h,?_⟩
      apply le_antisymm <;> by_contra! nu <;> nlinarith [sq_nonneg r,norm_nonneg (spinPlanarInnerRead b z)]
  · have eq:=congrArg (spinPlanarInnerChart b) (coord q).2
    exact ((spinPlanarInnerChart b).right_inv (coord q).1).symm.trans eq

theorem spinQuartic_negative_level {d:ℝ} (dp:0<d) (small:d<1/4) :
    Nonempty (SpinMorseLevelCircles {z:ℂ | spinPlanarMorseHeight z= -d} Bool) := by
  let r:=Real.sqrt (1/4-d)
  have rp:0<r:=Real.sqrt_pos.mpr (by linarith)
  have rr:r^2=1/4-d:=Real.sq_sqrt (by linarith)
  have rs:r<1/2:=by nlinarith
  choose u ur _ using (fun b=>spinQuartic_inner_circle b rp rs)
  refine ⟨spinMorseLevelCircles_of_cover u ?_ ?_⟩
  · intro i j ne
    rw [ur,ur]
    apply disjoint_left.mpr
    intro z hi hj
    have a:=hi.1
    have b:=hj.1
    cases i <;> cases j <;> simp_all [spinMorseArmSign] <;> linarith
  · ext z
    simp only [mem_iUnion,ur,mem_ofPred_eq]
    constructor
    · rintro ⟨b,_,h⟩
      linarith
    · intro h
      have im:z.im≠0:=by
        intro e
        simp [spinPlanarMorseHeight,e] at h
        nlinarith [sq_nonneg z.re]
      rcases lt_or_gt_of_ne im with neg|pos
      · exact ⟨false,by simpa [spinMorseArmSign] using neg,by linarith⟩
      · exact ⟨true,by simpa [spinMorseArmSign] using pos,by linarith⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuartic_outer_circle
#print axioms TwoAxisHelicoid.Paper.spinQuartic_negative_level
