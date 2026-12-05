import TwoAxisHelicoid.PaperUniformlyPositiveLowerChordsOfATrueCentralFacePatchGiveAnInjectiveProjectedDifferentialAndEverySufficientlyLowMaterialSeedHasSuchAGenuinePatch
import TwoAxisHelicoid.PaperOpenPhysicalPatchParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_projectively_regular_actual_sheet_inside_an_embedded_plane_domain_forces_the_domain_projection_differential_to_be_invertible_at_its_center
    (Ω:TopologicalSpace.Opens ℂ){A:Set E3}(e:Ω≃ₜA)(Z X:ℂ→E3)(P:E3→L[ℝ]ℂ)(p:Ω)
    (real:∀q:Ω,(e q).val=Z q)(zs:ContDiffAt ℝ ∞ Z p)(zi:Injective (fderiv ℝ Z p))
    (xs:ContDiffAt ℝ ∞ X 0)(ctr:X 0=Z p)(near:∀ᶠ t in 𝓝 (0:ℂ),X t∈A)
    (tr:Injective (fderiv ℝ (P ∘ X) 0)):Injective (fderiv ℝ (P ∘ Z) p):=by
  classical
  have emb:IsEmbedding (fun q:Ω=>Z q):=by
    have eq:(fun q:Ω=>Z q)=Subtype.val ∘ e:=funext (fun q=>(real q).symm)
    rw [eq];exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  let k(t:ℂ):Ω:=if h:X t∈A then e.symm ⟨X t,h⟩ else p
  have eq:∀ᶠ t in 𝓝 (0:ℂ),Z (k t)=X t:=by
    filter_upwards [near] with t ht
    rw [show k t=e.symm ⟨X t,ht⟩ by simp [k,ht],←real,e.apply_symm_apply] 
  have k0:k 0=p:=emb.injective (eq.self_of_nhds.trans ctr)
  have ck:ContinuousAt k 0:=emb.isInducing.continuousAt_iff.mpr (xs.continuousAt.congr_of_eventuallyEq eq)
  let g:=fun t=>(k t).val
  have g0:g 0=p.val:=congrArg Subtype.val k0
  have cg:ContinuousAt g 0:=continuous_subtype_val.continuousAt.comp ck
  have sg:ContDiffAt ℝ ∞ g 0:=contDiffAt_of_comp_immersion (g0 ▸ zs) (g0 ▸ zi) cg (xs.congr_of_eventuallyEq eq)
  have peq:(P ∘ Z) ∘ g=ᶠ[𝓝 (0:ℂ)] P ∘ X:=eq.mono (fun t h=>congrArg P h)
  have dz:DifferentiableAt ℝ (P ∘ Z) (g 0):=by rw [g0];exact P.differentiableAt.comp p.val (zs.differentiableAt (by simp))
  have chain:fderiv ℝ (P ∘ X) 0=(fderiv ℝ (P ∘ Z) p).comp (fderiv ℝ g 0):=by
    rw [←peq.fderiv_eq,fderiv_comp _ dz (sg.differentiableAt (by simp)),g0]
  have sur:Surjective (fderiv ℝ (P ∘ X) 0):=LinearMap.surjective_of_injective (f:=(fderiv ℝ (P ∘ X) 0).toLinearMap) tr
  apply (LinearMap.injective_iff_surjective (f:=(fderiv ℝ (P ∘ Z) p).toLinearMap)).mpr
  intro w
  obtain ⟨v,hv⟩:=sur w
  exact ⟨fderiv ℝ g 0 v,by rw [chain] at hv;exact hv⟩

theorem FirstMergerRawBlowdown.every_compact_regular_bottom_face_window_has_one_positive_threshold_for_true_projectively_nonsingular_disks_on_all_its_sufficiently_low_positive_material_sheets
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→
      ∃(R:ℝ)(X:ℂ→E3),0<R ∧ X 0=y ∧ (∀z∈ball (0:ℂ) R,X z∈D.atlas.leaf y) ∧
        ContDiffAt ℝ ∞ X 0 ∧ Injective (fderiv ℝ (P ∘ X) 0):=by
  classical
  intro P H
  by_cases non:K.Nonempty
  · choose η ep δ dp loc using fun w:K=>D.near_each_regular_face_point_every_sufficiently_low_seed_on_an_actual_positive_primary_leaf_has_a_true_disk_with_injective_centered_projected_differential flat (regular w w.property)
    let U(w:K):=ball w.val (η w/2)
    obtain ⟨F,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (ep _))⟩)
    obtain ⟨w,hw⟩:=non
    obtain ⟨v,vF,_⟩:=mem_iUnion₂.mp (cover hw)
    have fne:F.Nonempty:=⟨v,vF⟩
    let amount(z:K):=min (η z/2) (δ z)
    let r:=F.inf' fne amount
    have rp:0<r:=(Finset.lt_inf'_iff fne).mpr (fun z _=>lt_min (half_pos (ep _)) (dp _))
    refine ⟨r,rp,?_⟩
    intro x hx y yr near pos low
    obtain ⟨z,zF,hit⟩:=mem_iUnion₂.mp (cover hx)
    have sm:r≤amount z:=Finset.inf'_le _ zF
    have sr:r≤η z/2:=sm.trans (min_le_left _ _)
    have dist:dist y z.val<η z:=by change dist x z.val<η z/2 at hit;linarith only [dist_triangle y x z.val,near,sr,hit]
    exact loc z y yr dist pos (low.trans_le (sm.trans (min_le_right _ _)))
  · exact ⟨1,zero_lt_one,fun w hw=>(non ⟨w,hw⟩).elim⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_projectively_regular_actual_sheet_inside_an_embedded_plane_domain_forces_the_domain_projection_differential_to_be_invertible_at_its_center
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_compact_regular_bottom_face_window_has_one_positive_threshold_for_true_projectively_nonsingular_disks_on_all_its_sufficiently_low_positive_material_sheets

