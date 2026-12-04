import TwoAxisHelicoid.PaperSpinMorseFourArmCollar
import TwoAxisHelicoid.PaperSpinSaddleCoordinateWeight

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex Manifold
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spinMorsePartial_right_inv (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {z : ℂ} (hz:z∈c.target) : c (c.symm z)=z := c.right_inv hz

theorem spinMorseCrossRadius_continuous : Continuous spinMorseCrossRadius :=
  Complex.continuous_re.abs.max Complex.continuous_im.abs

theorem spinMorseCrossRadius_le_norm (z : ℂ) : spinMorseCrossRadius z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem spinMorseNorm_le_twice_cross (z : ℂ) : ‖z‖≤2*spinMorseCrossRadius z := by
  have h1 : |z.re| ≤ spinMorseCrossRadius z := le_max_left .. 
  have h2 : |z.im| ≤ spinMorseCrossRadius z := le_max_right .. 
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2*spinMorseCrossRadius z := by linarith

theorem spinMorseSquare_compact (r : ℝ) : IsCompact {z : ℂ | spinMorseCrossRadius z ≤ r} := by
  apply (isCompact_closedBall (0:ℂ) (2*r)).of_isClosed_subset (isClosed_le spinMorseCrossRadius_continuous continuous_const)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (spinMorseNorm_le_twice_cross z).trans (by linarith [show spinMorseCrossRadius z≤r from hz])

def spinMorseClosedSquare (c : PartialDiffeomorph Rp Rp Y ℂ ∞) (r : ℝ) : Set Y :=
  c.symm '' {z : ℂ | spinMorseCrossRadius z ≤ r}

def spinMorseOpenSquare (c : PartialDiffeomorph Rp Rp Y ℂ ∞) (r : ℝ) : Set Y :=
  c.source ∩ c ⁻¹' {z : ℂ | spinMorseCrossRadius z<r}

theorem spinMorseOpenSquare_open (c : PartialDiffeomorph Rp Rp Y ℂ ∞) (r : ℝ) : IsOpen (spinMorseOpenSquare c r) :=
  c.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt spinMorseCrossRadius_continuous continuous_const)

theorem spinMorseSquare_into_disk {r R : ℝ} (hr : 2*r<R) {z : ℂ} (hz : spinMorseCrossRadius z ≤ r) : z∈ball 0 R := by
  rw [mem_ball,dist_zero_right]
  linarith [spinMorseNorm_le_twice_cross z]

theorem spinMorseClosedSquare_compact (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {R r : ℝ}
    (disk : c.target=ball 0 R) (hr : 2*r<R) : IsCompact (spinMorseClosedSquare c r) :=
  (spinMorseSquare_compact r).image_of_continuousOn (c.symm.toOpenPartialHomeomorph.continuousOn.mono (fun z hz=>(show z∈c.target from disk ▸ spinMorseSquare_into_disk hr hz)))

theorem spinMorseClosedSquare_iff (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {R r : ℝ}
    (disk : c.target=ball 0 R) (hr : 2*r<R) (x : Y) :
    x∈spinMorseClosedSquare c r ↔ x∈c.source ∧ spinMorseCrossRadius (c x)≤r := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have ok : z∈c.target := disk ▸ spinMorseSquare_into_disk hr hz
    exact ⟨c.map_target ok,by rwa [spinMorsePartial_right_inv c ok]⟩
  · rintro ⟨xs,small⟩; exact ⟨c x,small,c.left_inv xs⟩

theorem spinMorseSquare_cover (c : PartialDiffeomorph Rp Rp Y ℂ ∞) {R l r : ℝ}
    (disk : c.target=ball 0 R) (hl : 2*l<R) (lr : l<r) :
    spinMorseOpenSquare c r ∪ (spinMorseClosedSquare c l)ᶜ=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x∈spinMorseClosedSquare c l
  · obtain ⟨hs,hx⟩ := (spinMorseClosedSquare_iff c disk hl x).mp h
    exact Or.inl ⟨hs,hx.trans_lt lr⟩
  · exact Or.inr h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseSquare_cover
