import TwoAxisHelicoid.PaperSpinPlanarPantsInnerDisks
import TwoAxisHelicoid.PaperSpinPlanarSaddleCoordinate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Topology Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinPlanarInner_open_disk {r : ℝ} (rp : 0<r) (rs : r<1/2) :
    (⋃ b : Bool, spinPlanarInnerChart b '' ball 0 r) = {z | spinPlanarMorseHeight z<r^2-1/4} := by
  ext z
  constructor
  · intro hz
    obtain ⟨b,u,hu,rfl⟩ := mem_iUnion.mp hz
    have hs := spinPlanarInner_disk_inside b rs (ball_subset_closedBall hu)
    have eq := spinPlanarInner_norm_height b (spinPlanarInnerChart b u)
    have inv : spinPlanarInnerRead b (spinPlanarInnerChart b u)=u := (spinPlanarInnerChart b).left_inv hs
    rw [inv] at eq
    have small : ‖u‖<r := by simpa only [mem_ball,dist_zero_right] using hu
    have lt := (sq_lt_sq₀ (norm_nonneg _) rp.le).mpr small
    change spinPlanarMorseHeight (spinPlanarInnerChart b u)<r^2-1/4
    linarith
  · intro hz
    change spinPlanarMorseHeight z<r^2-1/4 at hz
    have nz : z.im≠0 := by
      intro im
      simp only [spinPlanarMorseHeight,im,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),add_zero,sub_zero] at hz
      nlinarith [sq_nonneg z.re,(sq_lt_sq₀ rp.le (by norm_num : 0≤(1/2:ℝ))).mpr rs]
    let b := decide (0<z.im)
    have ht : z∈(spinPlanarInnerChart b).target := by
      change 0<spinMorseArmSign b*z.im
      by_cases hm : 0<z.im
      · simp [b,spinMorseArmSign,hm]
      · simpa [b,spinMorseArmSign,hm] using lt_of_le_of_ne (le_of_not_gt hm) nz
    have hb : (spinPlanarInnerChart b).symm z∈ball 0 r := by
      rw [mem_ball,dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) rp.le]
      change ‖spinPlanarInnerRead b z‖^2<r^2
      linarith [spinPlanarInner_norm_height b z]
    exact mem_iUnion.mpr ⟨b,(spinPlanarInnerChart b).symm z,hb,(spinPlanarInnerChart b).right_inv ht⟩

theorem spinPlanarInner_disks_disjoint {r : ℝ} (rs : r<1/2) :
    Disjoint (spinPlanarInnerChart false '' closedBall 0 r) (spinPlanarInnerChart true '' closedBall 0 r) := by
  apply disjoint_left.mpr
  rintro z ⟨u,hu,gu⟩ ⟨v,hv,gv⟩
  have h0 := (spinPlanarInnerChart false).map_source (spinPlanarInner_disk_inside false rs hu)
  have h1 := (spinPlanarInnerChart true).map_source (spinPlanarInner_disk_inside true rs hv)
  change 0<(-1:ℝ)*(spinPlanarInnerChart false u).im at h0
  change 0<(1:ℝ)*(spinPlanarInnerChart true v).im at h1
  rw [gu] at h0
  rw [gv] at h1
  linarith

theorem spinPlanar_three_boundary_disks {d : ℝ} (dp : 0<d) (small : d<1/4) :
    ∃ (k r : ℝ) (hk : 1<k), 0<r ∧ r<1/2 ∧
      spinPhysicalMorseBand spinPlanarMorseHeight 0 d =
        (spinPlanarOuterDif hk '' closedBall 0 (Real.sqrt k)) \
        (⋃ b : Bool, spinPlanarInnerChart b '' ball 0 r) ∧
      Disjoint (spinPlanarInnerChart false '' closedBall 0 r) (spinPlanarInnerChart true '' closedBall 0 r) := by
  let k := (1+Real.sqrt (1+4*d))/2
  let r := Real.sqrt (1/4-d)
  have sqrt' := Real.sq_sqrt (show 0≤1+4*d by linarith)
  have hk : 1<k := by dsimp [k];nlinarith [Real.sqrt_nonneg (1+4*d)]
  have ksq : k*(k-1)=d := by dsimp [k];nlinarith
  have rpos : 0<r := Real.sqrt_pos.mpr (by linarith)
  have rsq : r^2=1/4-d := Real.sq_sqrt (by linarith)
  have rs : r<1/2 := by nlinarith [rpos]
  refine ⟨k,r,hk,rpos,rs,?_,spinPlanarInner_disks_disjoint rs⟩
  rw [spinPlanarOuter_disk hk,spinPlanarInner_open_disk rpos rs,ksq,rsq]
  ext z
  change |spinPlanarMorseHeight z-0|≤d ↔ _ ≤ d ∧ ¬_ < 1/4-d-1/4
  rw [sub_zero,abs_le]
  constructor <;> rintro ⟨H,K⟩ <;> constructor <;> linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPlanar_three_boundary_disks
