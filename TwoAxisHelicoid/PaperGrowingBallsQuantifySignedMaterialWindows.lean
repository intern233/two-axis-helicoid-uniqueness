import TwoAxisHelicoid.PaperRadialMaterialLabelInActualCollar
import TwoAxisHelicoid.PaperDisjointCompactPositionAndIdealLabelSetsSeparate
import TwoAxisHelicoid.PaperRawTwoAxisSurfacesSupplyOppositeUnitBarriers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped RealInnerProductSpace
/-- On each chosen physical ball the normalized ideal sign has a uniform
one-sided bound beyond the two unit-height barriers. The point and radius
of the material chart are the actual ones. -/
theorem unit_barriers_give_signed_tests_on_arbitrary_physical_balls
    {Q:Type*}(d:Q → ℂ)(Z:ℕ → Q → E3){r:ℝ}(rp:0<r)(u:RoundEndIdealCircle r)
    (g:RoundEndIdealCircle r → ℝ)(ct:Continuous g)(m:E3)(un:‖m‖=1)(l:Filter ℕ)
    (endRad:∀δ:ℝ,0<δ → ∀ᶠ i in l,∀q:Q,1≤‖Z i q‖ → r<‖d q‖ ∧ ‖d q‖<r+δ)
    (sep:∀(K:Set E3)(U:Set (RoundEndIdealCircle r)),IsCompact K  →  IsCompact U  → 
      (((∀x∈K,1≤ inner ℝ x m) ∧ ∀w∈U,g w<0) ∨ ((∀x∈K,inner ℝ x m≤ -1) ∧ ∀w∈U,0<g w))  → 
      ∃δ>0,∀ᶠ i in l,∀x∈K,∀w∈U,∀q:Q,dist (Z i q) x<δ  →  δ≤ dist (d q) (w:ℂ)):
    ∀(B ε:ℝ),0<ε  →  ∀ᶠ i in l,∀q:Q,‖Z i q‖≤B  → 
      (1≤ inner ℝ (Z i q) m  →  -ε<g (roundMaterialDirection rp u (d q))) ∧
      (inner ℝ (Z i q) m≤ -1  →  g (roundMaterialDirection rp u (d q))<ε):=by
  intro B ε ep
  have circ:IsCompact {z:ℂ|‖z‖=r}:=by simpa only [sphere,dist_zero_right] using isCompact_sphere (0:ℂ) r
  let _:CompactSpace (RoundEndIdealCircle r):=isCompact_iff_compactSpace.mp circ
  let Kp:=closedBall (0:E3) B∩{x:E3|1≤ inner ℝ x m}
  let Kn:=closedBall (0:E3) B∩{x:E3|inner ℝ x m≤ -1}
  let Up:={w:RoundEndIdealCircle r|ε≤ g w}
  let Un:={w:RoundEndIdealCircle r|g w≤ -ε}
  have cp:IsCompact Kp:=(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have cn:IsCompact Kn:=(isCompact_closedBall _ _).inter_right (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨p,pp,high⟩:=sep Kp Un cp (isClosed_le ct continuous_const).isCompact (Or.inl ⟨fun _ h=>h.2,fun _ h=>lt_of_le_of_lt h (neg_neg_of_pos ep)⟩)
  obtain ⟨n,np,low⟩:=sep Kn Up cn (isClosed_le continuous_const ct).isCompact (Or.inr ⟨fun _ h=>h.2,fun _ h=>lt_of_lt_of_le ep h⟩)
  filter_upwards [high,low,endRad (min p n) (lt_min pp np)] with i pos neg rad
  intro q ball
  let w:=roundMaterialDirection rp u (d q)
  have main(z:E3):|inner ℝ z m|≤‖z‖:=by simpa only [un,mul_one] using abs_real_inner_le_norm z m
  have bound:Z i q∈closedBall 0 B:=by simpa only [mem_closedBall,dist_zero_right] using ball
  have distMark(a:1≤‖Z i q‖):dist (d q) (w:ℂ)< min p n:=by
    obtain ⟨r0,r1⟩:=rad q a
    rw [show dist (d q) (w:ℂ)=|‖d q‖-r| from round_material_direction_realizes_distance rp u (norm_pos_iff.mp (rp.trans r0)),abs_of_pos (sub_pos.mpr r0)]
    linarith
  constructor
  · intro a;by_contra! wrong
    have dpos:=pos (Z i q) ⟨bound,a⟩ w wrong q (by simpa only [dist_self] using pp)
    exact ((distMark (a.trans ((le_abs_self _).trans (main _)))).trans_le (min_le_left p n)).not_ge dpos
  · intro a;by_contra! wrong
    have dneg:=neg (Z i q) ⟨bound,a⟩ w wrong q (by simpa only [dist_self] using np)
    have lower:1≤|inner ℝ (Z i q) m|:=by rw [abs_of_neg (a.trans_lt (by norm_num))];linarith
    exact ((distMark (lower.trans (main _))).trans_le (min_le_right p n)).not_ge dneg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_barriers_give_signed_tests_on_arbitrary_physical_balls
