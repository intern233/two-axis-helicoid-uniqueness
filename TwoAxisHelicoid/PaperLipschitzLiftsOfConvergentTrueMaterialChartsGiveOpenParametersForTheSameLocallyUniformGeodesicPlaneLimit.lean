import TwoAxisHelicoid.PaperOriginalLipschitzMaterialDisksLiftIntoTheTrueRescaledNormalCoordinatesWithTheSameLipschitzConstantAndPrescribedCenter
import TwoAxisHelicoid.PaperLipschitzSameFilterCompactness
import TwoAxisHelicoid.PaperAnArbitraryContinuousInjectiveMaterialPlaneCoordinateIsAnOpenEmbedding
import TwoAxisHelicoid.CM1PushoffLoopAux
import TwoAxisHelicoid.CM1ConformalCompletion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology NNReal

/-- An injective physical disk which is a limit of disks with uniformly Lipschitz lifts into
the same whole-plane parametrizations gives an actual open parameter neighborhood there. -/
theorem a_limit_of_uniformly_lifted_injective_material_disks_provides_an_open_chart_of_the_same_limit_plane
    {I:Type*}(l:Ultrafilter I)(P:I→ℂ→E3)(F:ℂ→E3)(cf:Continuous F)
    (lim:TendstoLocallyUniformly P F (l:Filter I))(u:ℂ)
    (Y:I→ℂ→E3)(H:ℂ→E3){r B:ℝ}(rp:0<r)(nn:0≤B)(inj:InjOn H (ball 0 r))
    (val:∀x∈closedBall (0:ℂ) r,Tendsto (fun i=>Y i x) (l:Filter I) (𝓝 (H x)))
    (lift:∀ᶠ i in (l:Filter I),∃g:ℂ→ℂ,g 0=u ∧ (∀x∈closedBall (0:ℂ) r,P i (g x)=Y i x) ∧
      ∀x∈closedBall (0:ℂ) r,∀y∈closedBall (0:ℂ) r,dist (g x) (g y)≤B*dist x y):
    ∃G:C(ball (0:ℂ) r,ℂ),IsOpenEmbedding G ∧ G ⟨0,mem_ball_self rp⟩=u ∧
      LipschitzWith ⟨B,nn⟩ G ∧ ∀x:ball (0:ℂ) r,F (G x)=H x:=by
  classical
  let D:=closedBall (0:ℂ) r
  let row:=fun i (g:ℂ→ℂ)=>g 0=u ∧ (∀x∈D,P i (g x)=Y i x) ∧ ∀x∈D,∀y∈D,dist (g x) (g y)≤B*dist x y
  let g:=fun i=>if h:∃g:ℂ→ℂ,row i g then h.choose else fun _=>u
  have ready:∀ᶠ i in (l:Filter I),∃k,row i k:=lift
  have good:∀ᶠ i in (l:Filter I),row i (g i):=ready.mono fun i h=>by simpa only [g,dite_eq_left h] using h.choose_spec
  let K:ℝ≥0:=⟨B,nn⟩
  have bound(i:I):g i 0=u ∧ ∀x∈D,∀y∈D,dist (g i x) (g i y)≤B*dist x y:=by
    by_cases h:∃g:ℂ→ℂ,row i g
    · simpa only [g,dite_eq_left h] using And.intro h.choose_spec.1 h.choose_spec.2.2
    · simp only [g,dite_eq_right h,dist_self,true_and]
      exact fun x _ y _=>mul_nonneg nn dist_nonneg
  have z0:(0:ℂ)∈D:=mem_closedBall_self rp.le
  let h:=fun i (x:D)=>g i x
  have hL(i:I):LipschitzWith K (h i):=LipschitzWith.of_dist_le_mul (fun x y=>(bound i).2 x x.2 y y.2)
  have hb(i:I)(x:D):‖h i x‖≤‖u‖+B*r:=by
    have d:dist (h i x) u≤B*‖(x:ℂ)‖:=by simpa only [h,(bound i).1,dist_zero_right] using (bound i).2 x x.2 0 z0
    have big:=mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.2) nn
    have tri:=dist_triangle (h i x) u 0
    rw [dist_zero_right,dist_zero_right] at tri
    linarith
  let _ :CompactSpace D:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) r)
  obtain ⟨k,cv,kl⟩:=bounded_lipschitz_uniform_ultralimit l h hL hb
  let incl:ball (0:ℂ) r→D:=fun x=>⟨x.1,ball_subset_closedBall x.2⟩
  have ci:Continuous incl:=continuous_subtype_val.subtype_mk _
  let G:C(ball (0:ℂ) r,ℂ):=⟨k ∘ incl,k.continuous.comp ci⟩
  have factor(x:ball (0:ℂ) r):F (G x)=H x:=by
    have v:Tendsto (fun i=>h i (incl x)) (l:Filter I) (𝓝 (G x)):=cv.tendsto_at (incl x)
    have joint:Tendsto (fun i=>(i,h i (incl x))) (l:Filter I) ((l:Filter I) ×ˢ 𝓝 (G x)):=tendsto_id.prodMk v
    have together: Tendsto (fun i=>P i (h i (incl x))) (l:Filter I) (𝓝 (F (G x))):=
      (cf.continuousAt.tendsto.comp v).congr_uniformity ((tendstoLocallyUniformly_iff_forall_tendsto.mp lim (G x)).comp joint)
    apply tendsto_nhds_unique together
    apply (val x (incl x).2).congr'
    exact good.mono fun _ hr=>(hr.2.1 _ (incl x).2).symm
  have gi:Injective G:=by
    intro x y eq
    exact Subtype.ext (inj x.2 y.2 ((factor x).symm.trans ((congrArg F eq).trans (factor y))))
  let e:ball (0:ℂ) r ≃ₜ ℂ:=(cm1OpenDiskHomeomorphUnitBall rp).trans cm1BallHomeomorphComplex
  have op:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding (G ∘ e.symm) (G.continuous.comp e.symm.continuous) (gi.comp e.symm.injective)
  have identity:G=(G ∘ e.symm) ∘ e:=funext fun x=>congrArg G (e.symm_apply_apply x).symm
  refine ⟨G,identity ▸ op.comp e.isOpenEmbedding,?_,LipschitzWith.of_dist_le_mul (fun x y=>kl.dist_le_mul (incl x) (incl y)),factor⟩
  apply tendsto_nhds_unique (cv.tendsto_at ⟨0,z0⟩)
  exact tendsto_const_nhds.congr' (.of_forall (fun i=>(bound i).1.symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_limit_of_uniformly_lifted_injective_material_disks_provides_an_open_chart_of_the_same_limit_plane
