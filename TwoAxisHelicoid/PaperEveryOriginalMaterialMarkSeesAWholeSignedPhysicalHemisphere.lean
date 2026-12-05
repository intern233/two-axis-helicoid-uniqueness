import TwoAxisHelicoid.PaperOneRawBlowdownHasExactSignedAngularAreaAcrossBothEntireUnitPlanes
import TwoAxisHelicoid.PaperEveryNonzeroMaterialSampleGivesAJointDirectionalGaussLimitOnTheSameFilter
import TwoAxisHelicoid.PaperEachIdealJointGaussFiberCoversTheWholeTrueEquator
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
/-- A nonfillable original two-axis end has a fixed signed partition of its ideal
circle. Every point of the corresponding closed physical hemisphere, including every
azimuth at every latitude, occurs in the joint direction--Gauss cluster at each
mark. The two actual transverse-axis endpoints have the entire unit sphere. -/
theorem no_fill_every_material_mark_sees_its_entire_signed_spatial_hemisphere_and_each_transverse_end_sees_the_sphere
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m n:E3)(Γ:ℝ→M)(u v:RoundEndIdealCircle r),
      ((m=e1 ∧ n=e3) ∨ (m=e3 ∧ n=e1)) ∧ (∀t,(Γ t:E3)=t • n) ∧
      Tendsto (d ∘ Γ) atTop (𝓝 (u:ℂ)) ∧ Tendsto (fun t=>d (Γ (-t))) atTop (𝓝 (v:ℂ)) ∧ u≠v ∧
      ∃g:RoundEndIdealCircle r→ℝ,Continuous g ∧ (∀w,g w=0 ↔ w=v ∨ w=u) ∧
        (∀w:RoundEndIdealCircle r,∀x:E3,‖x‖=1 →
          ((0≤g w ∧ 0 ≤ inner ℝ m x) ∨ (g w≤0 ∧ inner ℝ m x≤0)) →
            ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N) ∧
        ∀w∈({u,v}:Set (RoundEndIdealCircle r)),∀x:E3,‖x‖=1 → ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N:=by
  obtain ⟨m,n,Γ,u,v,axes,ray,up,down,uv,a,P,L,l,A,sh,fine,org,blow,reg,hits,outside,flat,_,_,g,cg,zeros,_,_,_,planes⟩:=
    no_fill_one_original_blowdown_has_exact_signed_material_area_labels_across_both_entire_unit_planes s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  have all(w:RoundEndIdealCircle r)(x:E3)(unit:‖x‖=1)(side:(0≤g w ∧ 0 ≤ inner ℝ m x) ∨ (g w≤0 ∧ inner ℝ m x≤0)):
      ∃b:E3,(x,b)∈idealJointSpatialGaussCluster d w N:=by
    by_cases eq:inner ℝ m x=0
    · exact every_ideal_angle_carries_the_entire_unit_equator_in_its_joint_Gauss_fiber s hs normal hS j jp d rp rr atlas target cofinal core rad
        fine sh A org blow reg hits outside flat w x unit (by rw [real_inner_comm];exact eq)
    let h:=inner ℝ m x
    let t:=|h|⁻¹
    let y:=t • x
    have tp:0<t:=inv_pos.mpr (abs_pos.mpr eq)
    have ny:‖y‖=t:=by rw [show y=t • x from rfl,norm_smul,Real.norm_of_nonneg tp.le,unit,mul_one]
    have dir:‖y‖⁻¹ • y=x:=by rw [ny,show y=t • x from rfl,smul_smul,inv_mul_cancel₀ tp.ne',one_smul]
    have level:inner ℝ m y=t*h:=real_inner_smul_right _ _ _
    have F:(w:ℂ)∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) y:=by
      apply true_joint_angular_area_concentration_gives_an_actual_material_limit s j d a l fine y w
      rcases side with ⟨gw,hp⟩|⟨gw,hn⟩
      · have hh:0<h:=lt_of_le_of_ne hp (Ne.symm eq)
        have val:inner ℝ m y=1:=by rw [level,show t=h⁻¹ from congrArg Inv.inv (abs_of_pos hh),inv_mul_cancel₀ eq]
        exact ((planes w y).1 val).mpr gw
      · have hh:h<0:=lt_of_le_of_ne hn eq
        have val:inner ℝ m y= -1:=by rw [level,show t=(-h)⁻¹ from congrArg Inv.inv (abs_of_neg hh),inv_neg,neg_mul,inv_mul_cancel₀ eq]
        exact ((planes w y).2 val).mpr gw
    obtain ⟨_,b,_,_,_,joint⟩:=actual_nonzero_material_limit_gives_a_joint_original_direction_and_Gauss_limit s j jp normal d core target a A.positive l
      (sh.mono_left fine) (norm_pos_iff.mp (tp.trans_eq ny.symm)) w F
    exact ⟨b,dir ▸ joint⟩
  refine ⟨m,n,Γ,u,v,axes,ray,up,down,uv,g,cg,zeros,all,?_⟩
  intro w hw x unit
  have zw:g w=0:=(zeros w).mpr (by simpa only [mem_insert_iff,mem_singleton_iff,or_comm] using hw)
  exact all w x unit ((le_total 0 (inner ℝ m x)).imp (fun h=>⟨zw.ge,h⟩) (fun h=>⟨zw.le,h⟩))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_every_material_mark_sees_its_entire_signed_spatial_hemisphere_and_each_transverse_end_sees_the_sphere
