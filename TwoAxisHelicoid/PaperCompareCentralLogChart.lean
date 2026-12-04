import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Complex
open scoped Topology

/-- A lift defined over a connected space is unique as soon as the
projection is locally injective at every point of the first lift. -/
theorem eq_of_connected_lifts_locally_injective_along_one {I M N:Type*}
    [TopologicalSpace I][PreconnectedSpace I][TopologicalSpace M][T2Space M]
    (P:M→N)(f g:I→M)(cf:Continuous f)(cg:Continuous g)(proj:∀i,P (f i)=P (g i))
    (loc:∀i,∃V∈𝓝 (f i),InjOn P V)(o:I)(same:f o=g o):f=g:=by
  let E:={i:I|f i=g i}
  have cl:IsClosed E:=isClosed_eq cf cg
  have op:IsOpen E:=isOpen_iff_mem_nhds.mpr (by
    intro i eq
    obtain ⟨V,hV,inj⟩:=loc i
    have inF:=cf.continuousAt hV
    have inG:=cg.continuousAt (show V∈𝓝 (g i) from eq ▸ hV)
    filter_upwards [inF,inG] with j hf hg
    exact inj hf hg (proj j))
  have all:=IsClopen.eq_univ (s:=E) ⟨cl,op⟩ ⟨o,same⟩
  exact funext fun i=>(show i∈E from all ▸ mem_univ i)

/-- The projection of the central log chart uniquely determines a
continuous patch through its center while the projected quotient stays
in a fixed neighborhood of one. -/
theorem small_projection_patch_matches_log_chart :
    ∃α:ℝ,0<α ∧ ∀{M:Type} [TopologicalSpace M][T2Space M](P:M→ℂ)(cp:Continuous P)
      (F:C(closedBall (0:ℂ) 1,M))(o:M){p:ℂ},p≠0 → F ⟨0,by simp⟩=o →
      (∀z,P (F z)=Complex.exp z*p) →
      (∀z,∃V∈𝓝 (F z),InjOn P V) →
      ∀{r:ℝ},∀hr:0<r,∀Y:C(ball (0:ℂ) r,M),Y ⟨0,mem_ball_self hr⟩=o →
        (∀w,‖P (Y w)/p-1‖<α) → ∀w,∃z:closedBall (0:ℂ) 1,Y w=F z:=by
  have slit:(1:ℂ)∈slitPlane:=by simp
  have logn:Complex.log ⁻¹' (ball (0:ℂ) 1)∈𝓝 (1:ℂ):=
    (continuousAt_clog slit) (by simpa using (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one):ball (0:ℂ) 1∈𝓝 0))
  obtain ⟨α,ap,small⟩:=Metric.mem_nhds_iff.mp (inter_mem (isOpen_slitPlane.mem_nhds slit) logn)
  refine ⟨α,ap,?_⟩
  intro M instM instT P cp F o p pn Fo project loc r rp Y Yo near
  let U:=ball (0:ℂ) r
  let _ :PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) r).isPreconnected
  let W(w:U):=P (Y w)/p
  have cw:Continuous W:=(cp.comp Y.continuous).div_const p
  have props(w:U):W w∈slitPlane ∧ Complex.log (W w)∈ball (0:ℂ) 1:=small (by
    simpa only [mem_ball,dist_eq_norm] using near w)
  let Z(w:U):closedBall (0:ℂ) 1:=⟨Complex.log (W w),ball_subset_closedBall (props w).2⟩
  have cz:Continuous Z:=(cw.clog (fun w=>(props w).1)).subtype_mk _
  have eq:(F ∘ Z)=Y:=by
    refine eq_of_connected_lifts_locally_injective_along_one P _ _ (F.continuous.comp cz) Y.continuous
      (fun w=>?_) (fun w=>loc (Z w)) ⟨0,mem_ball_self rp⟩ ?_
    · change P (F (Z w))=P (Y w)
      rw [project]
      change Complex.exp (Complex.log (W w))*p=_
      rw [Complex.exp_log (slitPlane_ne_zero (props w).1)];exact div_mul_cancel₀ _ pn
    · have po:P o=p:=by have h:=project ⟨0,by simp⟩;rw [Fo] at h;simpa using h
      have zo:Z ⟨0,mem_ball_self rp⟩=⟨0,by simp⟩:=Subtype.ext (by simp [Z,W,Yo,po,pn])
      change F (Z ⟨0,mem_ball_self rp⟩)=Y ⟨0,mem_ball_self rp⟩
      rw [zo,Yo,Fo]
  exact fun w=>⟨Z w,(congrFun eq w).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eq_of_connected_lifts_locally_injective_along_one
#print axioms TwoAxisHelicoid.Paper.small_projection_patch_matches_log_chart
