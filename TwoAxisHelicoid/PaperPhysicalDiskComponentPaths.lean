import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
import TwoAxisHelicoid.PaperIntrinsicContactQuadraticObstacle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology NNReal
/-- A bi-Lipschitz parameter disk that is open inside the actual surface
captures a full component of an extrinsic ball. Every point of this
component joins the center by a curve with speed bounded by the
distortion times its actual extrinsic chord. -/
theorem physical_patch_traps_component_with_short_chords {M:Type*}[TopologicalSpace M][T2Space M]
    (X:M→E3)(f:ℂ→M){p:M}{R b B:ℝ}(rp:0<R)(bp:0<b)(Bp:0<B)
    (center:f 0=p)(cont:ContinuousOn f (closedBall 0 R))(op:IsOpen (f '' ball 0 R))
    (bi:∀u∈closedBall 0 R,∀v∈closedBall 0 R,b*dist u v≤dist (X (f u)) (X (f v)) ∧
      dist (X (f u)) (X (f v))≤B*dist u v):
    ∀q∈connectedComponentIn (X ⁻¹' ball (X p) (b*R)) p,HasShortPhysicalPath X p q ((B/b)*dist (X q) (X p)):=by
  let V:=f '' ball (0:ℂ) R
  let K:=f '' closedBall (0:ℂ) R
  let C:=connectedComponentIn (X ⁻¹' ball (X p) (b*R)) p
  have compact:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn cont
  have inc:V⊆K:=image_mono ball_subset_closedBall
  have inside:p∈C:=mem_connectedComponentIn (mem_ball_self (mul_pos bp rp))
  have pV:p∈V:=⟨0,mem_ball_self rp,center⟩
  have iz:(0:ℂ)∈closedBall 0 R:=mem_closedBall_self rp.le
  have dis:C∩(K∩Vᶜ)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨inC,⟨z,hz,rfl⟩,out⟩
    have far:R≤‖z‖:=le_of_not_gt (fun h=>out ⟨z,mem_ball_zero_iff.mpr h,rfl⟩)
    have near:dist (X (f z)) (X p)<b*R:=connectedComponentIn_subset (X ⁻¹' ball (X p) (b*R)) p inC
    have lower: b*‖z‖≤dist (X (f z)) (X p):=by simpa only [dist_zero_right,center] using (bi z hz 0 iz).1
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left far bp.le).trans lower)) near
  have cov:C⊆K∪Vᶜ:=fun y _=>by by_cases h:y∈V;exact Or.inl (inc h);exact Or.inr h
  have trap:C⊆K:=(isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn K Vᶜ compact.isClosed op.isClosed_compl cov dis).resolve_right (fun h=>h inside pV)
  intro q hq
  obtain ⟨z,hz,rfl⟩:=trap hq
  let u(t:unitInterval):ℂ:=(t:ℝ) • z
  have ud(t:unitInterval):u t∈closedBall (0:ℂ) R:=by
    rw [mem_closedBall_zero_iff]
    change ‖(t:ℝ) • z‖≤R
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) t.property.2).trans (mem_closedBall_zero_iff.mp hz)
  have uc:Continuous u:=continuous_subtype_val.smul continuous_const
  let γ:Path p (f z):={toFun:=fun t=>f (u t),continuous_toFun:=cont.comp_continuous uc ud,source':=by simp [u,center],target':=by simp [u]}
  let k:ℝ≥0:=⟨B*‖z‖,mul_nonneg Bp.le (norm_nonneg _)⟩
  have cost:b*‖z‖≤dist (X (f z)) (X p):=by simpa only [dist_zero_right,center] using (bi z hz 0 iz).1
  refine ⟨γ,k,?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change B*‖z‖≤(B/b)*dist (X (f z)) (X p)
    calc
      _ = (B/b)*(b*‖z‖):=by field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left cost (div_pos Bp bp).le
  · intro t s
    have d:dist (u t) (u s)=dist t s*‖z‖:=by
      rw [dist_eq_norm,show u t-u s=((t:ℝ)-(s:ℝ)) • z from (sub_smul _ _ _).symm,norm_smul]
      rfl
    exact (bi (u t) (ud t) (u s) (ud s)).2.trans_eq (by rw [d];change B*(dist t s*‖z‖)=(B*‖z‖)*dist t s;ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_patch_traps_component_with_short_chords
