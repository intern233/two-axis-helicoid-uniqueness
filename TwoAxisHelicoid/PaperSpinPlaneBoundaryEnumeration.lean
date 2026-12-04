import TwoAxisHelicoid.PaperSpinQuarticBoundaryCircles
import TwoAxisHelicoid.PaperSpinMorseModelTruncation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Complex Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

def spinMorsePlaneFace (k:SpinMorsePlaneKind) (hi:Bool) (d:ℝ) : Set ℂ:=
  {z | z∈k.region d ∧ k.height 1 z=(if hi then d else -d)}

def SpinMorsePlaneFaceIndex : SpinMorsePlaneKind→Bool→Type
  | .regular,_=>PEmpty
  | .extremum,true=>PUnit
  | .extremum,false=>PEmpty
  | .saddle,true=>PUnit
  | .saddle,false=>Bool

instance (k:SpinMorsePlaneKind) (hi:Bool):Finite (SpinMorsePlaneFaceIndex k hi):=by cases k <;> cases hi <;> dsimp [SpinMorsePlaneFaceIndex] <;> infer_instance

def spinMorseEmptyFace : SpinMorseLevelCircles (∅:Set ℂ) PEmpty:=
  spinMorseLevelCircles_of_cover (fun i=>nomatch i) (fun {i}=>nomatch i) (by simp)

def spinMorseOneFace (u:SpinEmbeddedCircle ℂ):SpinMorseLevelCircles (range u.curve.map) PUnit:=
  spinMorseLevelCircles_of_cover (I:=PUnit) (fun _=>u) (fun {i j} ne=>False.elim (ne (Subsingleton.elim i j))) (by ext z;constructor; intro m;obtain ⟨_,h⟩:=mem_iUnion.mp m;exact h;intro m;exact mem_iUnion.mpr ⟨PUnit.unit,m⟩)

theorem spinMorsePlaneFace_circles (k:SpinMorsePlaneKind) (hi:Bool) {d:ℝ} (dp:0<d)
    (small:k=.saddle → d<1/4) : Nonempty (SpinMorseLevelCircles (spinMorsePlaneFace k hi d) (SpinMorsePlaneFaceIndex k hi)) := by
  cases k with
  | regular=>
    have empty:spinMorsePlaneFace .regular hi d=∅:=by ext z;simp [spinMorsePlaneFace,SpinMorsePlaneKind.region]
    rw [empty]
    exact ⟨spinMorseEmptyFace⟩
  | extremum=>
    cases hi with
    | false=>
      have empty:spinMorsePlaneFace .extremum false d=∅:=by
        ext z
        change (_ ∧ 1*‖z‖^2= -d) ↔ False
        constructor
        · rintro ⟨_,h⟩
          linarith [sq_nonneg ‖z‖]
        · exact False.elim
      rw [empty];exact ⟨spinMorseEmptyFace⟩
    | true=>
      let c:PartialDiffeomorph Rp Rp ℂ ℂ ∞:=(Diffeomorph.refl Rp ℂ ∞).toPartialDiffeomorph
      obtain ⟨u,_,ru⟩:=spin_embedded_coordinate_circle c (Real.sqrt_pos.mpr dp) (fun _ _=>trivial)
      have same:spinMorsePlaneFace .extremum true d=range u.curve.map:=by
        ext z
        rw [ru]
        change (z∈closedBall 0 (Real.sqrt d) ∧ 1*‖z‖^2=d) ↔ (_ ∧ z∈sphere 0 (Real.sqrt d))
        rw [mem_closedBall,mem_sphere,dist_zero_right,one_mul]
        constructor
        · rintro ⟨_,h⟩
          exact ⟨trivial,(Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg Real.sqrt h)⟩
        · rintro ⟨_,n⟩
          exact ⟨n.le,n ▸ Real.sq_sqrt dp.le⟩
      rw [same];exact ⟨spinMorseOneFace u⟩
  | saddle=>
    have face (b:Bool):spinMorsePlaneFace .saddle b d={z:ℂ | spinPlanarMorseHeight z=if b then d else -d}:=by
      ext z
      change (|spinPlanarMorseHeight z-0|≤d ∧ 1*spinPlanarMorseHeight z= _) ↔ _
      simp only [sub_zero,one_mul,mem_ofPred_eq]
      refine ⟨And.right,fun h=>⟨?_,h⟩⟩
      rw [h];cases b <;> simp [abs_of_pos dp]
    rw [face]
    cases hi with
    | false=>exact spinQuartic_negative_level dp (small rfl)
    | true=>
      let k:=(1+Real.sqrt (1+4*d))/2
      have hr:=Real.sq_sqrt (show 0≤1+4*d by linarith)
      have hk:1<k:=by dsimp [k];nlinarith [Real.sqrt_nonneg (1+4*d)]
      have kd:k*(k-1)=d:=by dsimp [k];nlinarith
      obtain ⟨u,ru,_⟩:=spinQuartic_outer_circle hk
      rw [kd] at ru
      exact ⟨ru ▸ spinMorseOneFace u⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorsePlaneFace_circles
