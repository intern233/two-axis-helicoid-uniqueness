import TwoAxisHelicoid.PaperEveryGenuinePureImaginaryExteriorRayHasOneNormalSignOnAllItsSufficientlyDistantZeroHeightMaterialSamples
import TwoAxisHelicoid.PaperTranslatedHeightInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
/-- A genuine simple height pole supplies both inverse directions together
with a connected positive imaginary ray. The materials in a far projected
cylinder on that side have one oriented normal sign. -/
theorem actual_connected_low_cylinders_and_a_true_physical_height_pole_determine_the_normal_sign_on_its_whole_upper_side
    {M:Type*}[TopologicalSpace M](E:PuncturedComplexEnd M)(P:M → ℂ)(cp:Continuous P)
    (h n:M → ℝ)(nc:Continuous n)
    {B η:ℝ}(ep:0<η)
    (connected:∀p:M,B≤‖P p‖ → |h p|≤η*‖P p‖ → 
      let C:={q:M|‖P q‖=‖P p‖ ∧ |h q|≤‖P p‖}
      p∈C ∧ (∀q∈C,n q≠0) ∧ ∃q∈connectedComponentIn C p,h q=0)
    (esc:∀r:ℝ,∀ᶠ p in cocompact M,h p=0 → r≤‖P p‖)
    (W:ℂ → ℂ)(b:ℝ)(mer:MeromorphicAt W 0)(ord:meromorphicOrderAt W 0=(-1:ℤ))
    (height:∀ᶠ z in 𝓝[≠] (0:ℂ),(W z).re=h (E.coord.symm z))
    (axis:∀ᶠ z in 𝓝[≠] (0:ℂ),(W z-I*(b/2:ℝ)).im=0 → P (E.coord.symm z)=0):
    ∃(direct:Bool)(D:ℝ),0<D ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      D≤‖P (E.coord.symm z)‖ → |h (E.coord.symm z)|≤η*‖P (E.coord.symm z)‖ → 0<(W z-I*(b/2:ℝ)).im → 
        if direct then n (E.coord.symm z)<0 else 0<n (E.coord.symm z):=by
  let F:=fun z:ℂ=>W z-I*(b/2:ℝ)
  obtain ⟨K,kt,ht,left,right⟩:=simple_pole_translated_exterior_inverse mer ord (-(I*(b/2:ℝ)))
  change Tendsto (fun z=>W z+ -(I*(b/2:ℝ))) (𝓝[≠] (0:ℂ)) (cobounded ℂ) at ht
  have Ft:Tendsto F (𝓝[≠] (0:ℂ)) (cobounded ℂ):=by simpa only [F,sub_eq_add_neg] using ht
  have inv:∀ᶠ z in 𝓝[≠] (0:ℂ),K (F z)=z:=by simpa only [F,sub_eq_add_neg] using left
  have right':∀ᶠ w in cobounded ℂ,F (K w)=w ∧ AnalyticAt ℂ K w:=by simpa only [F,sub_eq_add_neg] using right
  have fReal:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z):=by simpa [F] using height
  have src:∀ᶠ p:M in cocompact M,p∈E.coord.source:=by
    exact mem_cocompact.mpr ⟨_,E.compact_core,by simp⟩
  have target:∀ᶠ z in 𝓝[≠] (0:ℂ),z∈E.coord.target:=by
    rw [E.target_eq];exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have zero:Tendsto E.coord (cocompact M) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨E.to_zero,src.mono fun _ hp=>E.coord_ne_zero hp⟩
  have capture {Q:M → Prop}(event:∀ᶠ p in cocompact M,Q p):∃A:ℝ,∀p:M,A≤‖P p‖ → Q p:=by
    obtain ⟨L,cl,out⟩:=mem_cocompact.mp event
    obtain ⟨a,cap⟩:=cl.exists_bound_of_continuousOn cp.continuousOn
    exact ⟨a+1,fun p far=>out (fun inL=>by linarith only [far,cap p inL])⟩
  let H:=F ∘ E.coord
  let G:=E.coord.symm ∘ K
  have fc:∀ᶠ z in 𝓝[≠] (0:ℂ),ContinuousAt F z:=mer.eventually_analyticAt.mono (fun z hz=>hz.continuousAt.sub continuousAt_const)
  obtain ⟨A,near⟩:=capture (show ∀ᶠ p in cocompact M,ContinuousAt H p ∧ ((H p).im=0 → P p=0) from by
    filter_upwards [src,zero.eventually fc,zero.eventually axis] with p mem hol ax
    exact ⟨hol.comp (E.coord.continuousAt mem),by simpa only [H,Function.comp_apply,E.coord.left_inv mem] using ax⟩)
  have recover:∀T:ℝ,∃A':ℝ,∀p:M,A'≤‖P p‖ → T≤‖H p‖ ∧ G (H p)=p ∧ (H p).re=h p:=by
    intro T
    apply capture
    filter_upwards [src,zero.eventually inv,zero.eventually fReal,(Ft.comp zero).eventually (eventually_cobounded_le_norm (E:=ℂ) T)] with p mem iv real cap
    exact ⟨cap,by simp only [G,H,Function.comp_apply,iv,E.coord.left_inv mem],by simpa only [H,Function.comp_apply,E.coord.left_inv mem] using real⟩
  let γ:=fun t:ℝ=>(t:ℂ)*I
  have gc:Continuous γ:=continuous_ofReal.mul continuous_const
  have gt:Tendsto γ atTop (cobounded ℂ):=tendsto_norm_atTop_iff_cobounded.mp (by
    apply (tendsto_id: Tendsto (id:ℝ → ℝ) atTop atTop).congr' 
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t hp
    simp [γ,Real.norm_of_nonneg hp])
  have ray:∀ᶠ t:ℝ in atTop,ContinuousAt (fun u:ℝ=>n (G ((u:ℂ)*I))) t ∧ n (G ((t:ℂ)*I))≠0:=by
    filter_upwards [gt.eventually right',(kt.comp gt).eventually fReal,(kt.comp gt).eventually target,(E.from_zero.comp (kt.comp gt)).eventually (esc B)] with t rich real mem far
    have vanish:h (G (γ t))=0:=by
      change (F (K (γ t))).re=h (G (γ t)) at real
      rw [←real,rich.1];simp [γ]
    have prop:=connected (G (γ t)) (far vanish) (by rw [vanish,abs_zero];exact mul_nonneg ep.le (norm_nonneg _))
    exact ⟨nc.continuousAt.comp ((E.coord.symm.continuousAt mem).comp (rich.2.continuousAt.comp gc.continuousAt)),prop.2.1 _ prop.1⟩
  obtain ⟨direct,D,pure⟩:=every_true_positive_pure_imaginary_exterior_height_ray_selects_one_oriented_normal_sign P h n H G recover ray
  let A':=max A 1
  have reg(p:M)(far:A'≤‖P p‖):ContinuousAt (fun q:M=>(H q).im) p ∧ (H p).im≠0:=by
    obtain ⟨cont,ax⟩:=near p ((le_max_left _ _).trans far)
    exact ⟨continuous_im.continuousAt.comp cont,fun e=>by have a:1≤‖P p‖:=(le_max_right _ _).trans far;rw [ax e,norm_zero] at a;norm_num at a⟩
  have all:=the_oriented_normal_sign_on_the_positive_pure_imaginary_height_ray_controls_every_low_original_material_sample P h n (fun q=>(H q).im) nc connected reg direct pure
  refine ⟨direct,max B (max A' D),by linarith only [le_max_right B (max A' D),le_max_left A' D,le_max_right A 1],?_⟩
  filter_upwards [target] with z mem far low pos
  apply all _ far low
  simpa only [H,Function.comp_apply,E.coord.right_inv mem] using pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_connected_low_cylinders_and_a_true_physical_height_pole_determine_the_normal_sign_on_its_whole_upper_side
