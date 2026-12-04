import TwoAxisHelicoid.PaperSpinJoukowskiSphereCaps
import TwoAxisHelicoid.PaperSpinStandardBranchBaseDomain
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

def spinDiskInterior {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (d:SpinParamDisk Y) (r:ℝ):Set Y:=
  d.chart.symm '' ball 0 r

theorem spin_small_Joukowski_cap_iff {v:ℂ}:SpinRiemannSphere.finite v∈spinDiskInterior (spinFinitePairSphereDisk false) (4/3) ↔
    ‖v‖<1 ∧ ‖spinJoukowskiCapRead v‖<4/3:=by
  constructor
  · rintro ⟨t,ht,e⟩
    have te:‖t‖<4/3:=by simpa only [mem_ball,dist_zero_right] using ht
    have a:spinJoukowskiCapInverse t=v:=OnePoint.coe_injective e
    obtain ⟨_,small,inv⟩:=spinJoukowskiCapInverse_good (show ‖t‖<2 by linarith)
    rw [←a,inv]
    exact ⟨small,te⟩
  · rintro ⟨small,m⟩
    refine ⟨spinJoukowskiCapRead v,by simpa only [mem_ball,dist_zero_right] using m,?_⟩
    obtain ⟨_,far,inv⟩:=spinJoukowskiCapInverse_good (show ‖spinJoukowskiCapRead v‖<2 by linarith)
    exact congrArg SpinRiemannSphere.finite (spinJoukowskiCapRead_injective far small inv)

theorem spin_large_Joukowski_cap_iff (p:SpinRiemannSphere):p∈spinDiskInterior (spinFinitePairSphereDisk true) (4/3) ↔
    SpinRiemannSphere.inversion p∈spinDiskInterior (spinFinitePairSphereDisk false) (4/3):=by
  have invol:∀p:SpinRiemannSphere,SpinRiemannSphere.inversion (SpinRiemannSphere.inversion p)=p:=onePointComplexInv_involutive
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,(invol _).symm⟩
  · rintro ⟨t,ht,e⟩
    exact ⟨t,ht,(congrArg SpinRiemannSphere.inversion e).trans (invol p)⟩

theorem spinJoukowskiCapRead_base (j:ℕ) {v:ℂ} (nonzero:v≠0):spinJoukowskiCapRead v=(spinJoukowskiBase j v-spinBranchPairCenter j)⁻¹:=by
  have eq:spinJoukowskiBase j v-spinBranchPairCenter j=(1+v^2)/(4*v):=by
    dsimp [spinJoukowskiBase]
    rw [add_sub_cancel_left]
    field_simp
    ring
  rw [eq,inv_div]
  rfl

theorem spinJoukowski_distance_at_unit (j:ℕ) {v:ℂ} (unit:‖v‖=1):
    dist (spinJoukowskiBase j v) (spinBranchPairCenter j)≤1/2:=by
  rw [dist_eq_norm,spinJoukowskiBase,add_sub_cancel_left,norm_div]
  have tri:=norm_add_le v v⁻¹
  rw [norm_inv,unit,inv_one] at tri
  norm_num
  linarith

theorem spinJoukowski_far_iff {v:ℂ} {j:ℕ} (nonzero:v≠0) (unit:‖v‖≠1):
    3/4<dist (spinJoukowskiBase j v) (spinBranchPairCenter j) ↔ ‖spinJoukowskiCapRead v‖<4/3:=by
  have neq:spinJoukowskiBase j v-spinBranchPairCenter j≠0:=by
    intro h
    change spinBranchPairCenter j+(v+v⁻¹)/4-spinBranchPairCenter j=0 at h
    rw [add_sub_cancel_left] at h
    have hn:v+v⁻¹=0:=(div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have neg:v= -v⁻¹:=eq_neg_of_add_eq_zero_left hn
    have nr:‖v‖=‖v‖⁻¹:=by simpa only [norm_neg,norm_inv] using congrArg norm neg
    apply unit
    have npos:=norm_pos_iff.mpr nonzero
    have eq:‖v‖*‖v‖=1:=(congrArg (fun x=>‖v‖*x) nr).trans (mul_inv_cancel₀ npos.ne')
    nlinarith
  rw [spinJoukowskiCapRead_base j nonzero,norm_inv,dist_eq_norm,inv_lt_comm₀ (norm_pos_iff.mpr neq) (by norm_num)]
  norm_num

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_small_Joukowski_cap_iff
#print axioms TwoAxisHelicoid.Paper.spinJoukowski_far_iff
