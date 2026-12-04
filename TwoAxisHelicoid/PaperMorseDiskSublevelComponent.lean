import TwoAxisHelicoid.PaperPositiveHessianMorseDisk
import Mathlib.Topology.Connected.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology

/-- In a physical minimum disk coordinate the full connected component of
every sufficiently small closed sublevel is exactly the image of a compact
round disk, even if the ambient surface is noncompact. -/
theorem disk_coordinate_recovers_entire_sublevel_component
    {M:Type*} [TopologicalSpace M] [T2Space M] {f:M→ℝ} {p:M}
    (J:OpenPartialHomeomorph M ℂ) (pin:p∈J.source) (cent:J p=0)
    (formula:∀ᶠ w in 𝓝 p,f w=f p+‖J w‖^2) :
    ∃ s:ℝ,0<s ∧ ball (0:ℂ) s⊆J.target ∧ ∀ r:ℝ,0<r → r<s →
      connectedComponentIn {w|f w≤f p+r^2} p=J.symm '' closedBall (0:ℂ) r ∧
      IsCompact (connectedComponentIn {w|f w≤f p+r^2} p) := by
  have tar:(0:ℂ)∈J.target:=cent ▸ J.map_source pin
  have back:J.symm 0=p:=cent ▸ J.left_inv pin
  have cv:Tendsto J.symm (𝓝 (0:ℂ)) (𝓝 p):=back ▸ (J.symm.continuousAt tar).tendsto
  have good:∀ᶠ z in 𝓝 (0:ℂ),z∈J.target ∧ f (J.symm z)=f p+‖z‖^2:=by
    filter_upwards [J.open_target.mem_nhds tar,cv.eventually formula] with z h eq
    exact ⟨h,by simpa only [J.right_inv h] using eq⟩
  obtain ⟨s,sp,allgood⟩:=Metric.mem_nhds_iff.mp good
  refine ⟨s,sp,fun z hz=>(allgood hz).1,?_⟩
  intro r rp rs
  let B:Set ℂ:=closedBall 0 r
  let K:Set M:=J.symm '' B
  let S:Set M:={w|f w≤f p+r^2}
  let A:=connectedComponentIn S p
  let U:Set M:=J.source∩J ⁻¹' ball 0 s
  have op:IsOpen U:=J.isOpen_inter_preimage isOpen_ball
  have inTar:B⊆J.target:=fun z hz=>(allgood (closedBall_subset_ball rs hz)).1
  have small:B⊆ball 0 s:=closedBall_subset_ball rs
  have ck:IsCompact K:=(isCompact_closedBall (0:ℂ) r).image_of_continuousOn (J.symm.continuousOn.mono inTar)
  have pk:p∈K:=⟨0,mem_closedBall_self rp.le,back⟩
  have ps:p∈S:=by change f p≤f p+r^2;linarith [sq_nonneg r]
  have pa:p∈A:=mem_connectedComponentIn ps
  have pu:p∈U:=⟨pin,by change J p∈ball 0 s;rw [cent];exact mem_ball_self sp⟩
  have ks:K⊆S:=by
    rintro _ ⟨z,hz,rfl⟩
    change f (J.symm z)≤f p+r^2
    rw [(allgood (small hz)).2]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) 2]
  have ku:K⊆U:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨J.map_target (inTar hz),by change J (J.symm z)∈ball 0 s;rw [J.right_inv (inTar hz)];exact small hz⟩
  have cap:∀ y∈S,y∈U → y∈K:=by
    intro y ys yu
    have eq:= (allgood yu.2).2
    rw [J.left_inv yu.1] at eq
    have yy:‖J y‖≤r:=by
      change f y≤f p+r^2 at ys
      nlinarith [norm_nonneg (J y)]
    exact ⟨J y,mem_closedBall_zero_iff.mpr yy,J.left_inv yu.1⟩
  have ka:K⊆A:=((convex_closedBall (0:ℂ) r).isPreconnected.image _ (J.symm.continuousOn.mono inTar)).subset_connectedComponentIn pk ks
  have ak:A⊆K:=by
    intro q qa
    by_contra outside
    have cover:A⊆U∪Kᶜ:=fun y h=>by by_cases hk:y∈K;exact Or.inl (ku hk);exact Or.inr hk
    obtain ⟨y,ya,yu,yk⟩:=isPreconnected_connectedComponentIn (F:=S) (x:=p) U (Kᶜ) op ck.isClosed.isOpen_compl cover ⟨p,pa,pu⟩ ⟨q,qa,outside⟩
    exact yk (cap y (connectedComponentIn_subset S p ya) yu)
  change A=K ∧ IsCompact A
  rw [ak.antisymm ka]
  exact ⟨rfl,ck⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disk_coordinate_recovers_entire_sublevel_component
