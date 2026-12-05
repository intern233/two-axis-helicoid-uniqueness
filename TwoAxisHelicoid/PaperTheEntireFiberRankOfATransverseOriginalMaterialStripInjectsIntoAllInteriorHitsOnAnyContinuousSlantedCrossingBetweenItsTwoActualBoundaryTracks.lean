import TwoAxisHelicoid.PaperPhysicalSheetBandCover
import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff unitInterval
private theorem sheets_in_one_real_covering_strip_inject_into_the_interior_hits_of_any_crossing
    (F:unitInterval→Set ℝ)(u v c:C(unitInterval,ℝ))(lt:∀t,u t<v t)
    (inc:∀t,u t∈F t ∧ v t∈F t)(start:c 0=u 0)(finish:c 1=v 1):
    let B:=fun t=>Icc (u t) (v t) ∩ F t
    let D:Type:={w:unitInterval×ℝ// w.2∈B w.1}
    let π:=fun w:D=>w.val.1
    IsCoveringMap π → Nonempty (↥(Ioo (u 0) (v 0) ∩ F 0) ↪ {t:unitInterval|0<t ∧ t<1 ∧ c t∈F t}):=by
  intro B D π cov
  classical
  let T:=Ioo (u 0) (v 0) ∩ F 0
  let base:=fun b:T=>(⟨(0,b.val),⟨⟨b.property.1.1.le,b.property.1.2.le⟩,b.property.2⟩⟩:D)
  let line:=ContinuousMap.id unitInterval
  let L:=fun b:T=>cov.liftPath line (base b) (by rfl)
  have lπ(b:T):π ∘ L b=id:=cov.liftPath_lifts ..
  have l0(b:T):L b 0=base b:=cov.liftPath_zero ..
  let H:=fun (b:T)(t:unitInterval)=>(L b t).val.2
  have hc(b:T):Continuous (H b):=continuous_snd.comp (continuous_subtype_val.comp (L b).continuous)
  have coord(b:T)(t:unitInterval):(L b t).val.1=t:=congrFun (lπ b) t
  have mark(b:T)(t:unitInterval):H b t∈B t:=by
    exact (congrArg (fun v=>H b t∈B v) (coord b t)).mp (L b t).property
  let upper:=fun t:unitInterval=>(⟨(t,v t),⟨⟨(lt t).le,le_rfl⟩,(inc t).2⟩⟩:D)
  have cu:Continuous upper:=(continuous_id.prodMk v.continuous).subtype_mk _
  have below(b:T):H b 1<v 1:=by
    apply lt_of_le_of_ne (mark b 1).1.2
    intro eq
    have join:L b 1=upper 1:=Subtype.ext (Prod.ext (coord b 1) eq)
    have all:=cov.eq_of_comp_eq (L b).continuous cu (lπ b) 1 join
    have dis:=congrArg (fun z:D=>z.val.2) (congrFun all 0)
    rw [l0] at dis
    exact b.property.1.2.ne dis
  have left(b:T):H b 0=b.val:=congrArg (fun z:D=>z.val.2) (l0 b)
  have hit(b:T):∃t:unitInterval,0<t ∧ t<1 ∧ H b t=c t:=by
    have front:c 0<H b 0:=by rw [start,left];exact b.property.1.1
    have back:H b 1<c 1:=by rw [finish];exact below b
    obtain ⟨t,eq⟩:=intermediate_value_univ₂ (a:=(0:unitInterval)) (b:=1) c.continuous (hc b) front.le back.le
    refine ⟨t,lt_of_le_of_ne (bot_le) ?_,lt_of_le_of_ne le_top ?_,eq.symm⟩
    · rintro rfl;exact front.ne eq
    · rintro rfl;exact back.ne eq.symm
  choose τ aτ bτ eqτ using hit
  let crossing:=fun b:T=>(⟨τ b,aτ b,bτ b,(eqτ b) ▸ (mark b (τ b)).2⟩:{t:unitInterval|0<t ∧ t<1 ∧ c t∈F t})
  refine ⟨⟨crossing,?_⟩⟩
  intro b d eq
  have time:τ b=τ d:=congrArg Subtype.val eq
  have mid:H b (τ b)=H d (τ b):=(eqτ b).trans (time ▸ (eqτ d).symm)
  have same:L b (τ b)=L d (τ b):=Subtype.ext (Prod.ext ((coord _ _).trans (coord _ _).symm) mid)
  have all:=cov.eq_of_comp_eq (L b).continuous (L d).continuous ((lπ b).trans (lπ d).symm) (τ b) same
  apply Subtype.ext
  have init:=congrArg (fun z:D=>z.val.2) (congrFun all 0)
  rwa [l0,l0] at init

theorem the_full_open_fiber_between_two_transverse_original_material_tracks_injects_into_the_actual_interior_intersections_of_any_continuous_crossing_from_its_lower_to_its_upper_edge
    {M:Type*}[TopologicalSpace M][ChartedSpace ℂ M]{Ω:Set ℂ}(op:IsOpen Ω)
    (X V:ℂ→E3)(Y N:M→E3)(emb:IsClosedEmbedding Y)(sx:ContDiffOn ℝ ∞ X Ω)(sv:ContDiffOn ℝ ∞ V Ω)(nc:Continuous N)
    (chart:∀p:M,let e:=chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧ ∀w,inner ℝ (fderiv ℝ (Y ∘ e.symm) (e p) w) (N p)=0)
    (γ:C(unitInterval,ℂ))(inside:∀t,γ t∈Ω)(u v c:C(unitInterval,ℝ))(lt:∀t,u t<v t)
    (ends:c 0=u 0)(end':c 1=v 1)(hu:∀t,X (γ t)+u t • V (γ t)∈range Y)(hv:∀t,X (γ t)+v t • V (γ t)∈range Y)
    (trans:∀t b,b∈Icc (u t) (v t)→∀p:M,X (γ t)+b • V (γ t)=Y p→inner ℝ (V (γ t)) (N p)≠0):
    Nonempty (({b:ℝ|u 0<b ∧ b<v 0 ∧ X (γ 0)+b • V (γ 0)∈range Y}) ↪ {t:unitInterval|0<t ∧ t<1 ∧ X (γ t)+c t • V (γ t)∈range Y}):=by
  let F:=fun t:unitInterval=>{b:ℝ|X (γ t)+b • V (γ t)∈range Y}
  obtain ⟨_,cov,_⟩:=physical_normal_strip_finite_cover op X V Y N emb sx sv nc chart γ.continuous inside u.continuous v.continuous lt hu hv trans
  obtain ⟨j⟩:=sheets_in_one_real_covering_strip_inject_into_the_interior_hits_of_any_crossing F u v c lt (fun t=>⟨hu t,hv t⟩) ends end' cov
  refine ⟨⟨fun b=>j ⟨b.val,⟨b.property.1,b.property.2.1⟩,b.property.2.2⟩,?_⟩⟩
  intro b d eq
  apply Subtype.ext
  exact congrArg (fun w:↥(Ioo (u 0) (v 0) ∩ F 0)=>w.val) (j.injective eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_open_fiber_between_two_transverse_original_material_tracks_injects_into_the_actual_interior_intersections_of_any_continuous_crossing_from_its_lower_to_its_upper_edge
