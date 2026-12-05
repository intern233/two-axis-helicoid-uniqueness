import TwoAxisHelicoid.PaperTheGenuineRadialLogarithmicPatchesAlongOneNonflatPrimaryLeafMatchOnEveryEntireAngularEdgeOfPrescribedFiniteWidth
import TwoAxisHelicoid.PaperGlueRadialTimeStrips
set_option maxHeartbeats 1250000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {V:ℝ}(vp:0<V):
    let P:=concentrationPlaneProjection flat.1
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃F:C(Ici (0:ℝ)×Icc (-V) V,E3),F ((⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩:Ici (0:ℝ)),⟨0,neg_nonpos.mpr vp.le,vp.le⟩)=y ∧
        ∀u,F u∈D.atlas.leaf y ∧ P (F u)=Complex.exp ((u.1.val:ℂ)+(u.2.val:ℂ)*I)*P y ∧
          inner ℝ (F u) n∈Ioc (0:ℝ) (C*Real.exp (u.1.val/2)*inner ℝ y n) := by
  intro P
  obtain ⟨L,lp,supply⟩:=at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges D flat normal
  obtain ⟨B,bp,d,dp,draw⟩:=supply V vp
  let C:=minimalGraphSeparationHarnackConstant^2*Real.exp ((L+V)/4)
  have cp:0<C:=mul_pos (sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)) (Real.exp_pos _)
  refine ⟨C,cp,B,bp,d,dp,?_⟩
  intro y yr far nf low
  obtain ⟨G,gy,match',data⟩:=draw y yr far nf low
  let J:=Icc (-V) V
  let φ:unitInterval×J→ℂ:=fun p=>((p.1.val*L:ℝ):ℂ)+(p.2.val:ℂ)*I
  have cφ:Continuous φ:=(Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  have inK(p:unitInterval×J):φ p∈closedBall (0:ℂ) (L+V):=by
    rw [mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg p.1.property.1 lp.le),norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left lp.le p.1.property.2) (abs_le.mpr p.2.property)
  let γ(j:ℕ):C(unitInterval×J,E3):=⟨fun p=>G j (φ p),(data j).1.comp_continuous cφ inK⟩
  have seam(j:ℕ)(v:J):γ j (1,v)=γ (j+1) (0,v):=by
    simpa [γ,φ] using match' j v.val v.property
  obtain ⟨H,records⟩:=glue_continuous_halfline_strips γ seam
  let half:=Ici (0:ℝ)
  let time:half→half:=fun r=>⟨r.val/L,div_nonneg r.property lp.le⟩
  have ct:Continuous time:=Continuous.subtype_mk (continuous_subtype_val.div_const L) _
  let F:C(half×J,E3):=⟨fun p=>H (time p.1,p.2),H.continuous.comp ((ct.comp continuous_fst).prodMk continuous_snd)⟩
  let z:J:=⟨0,neg_nonpos.mpr vp.le,vp.le⟩
  refine ⟨F,?_,?_⟩
  · have eq:=records 0 0 z
    simpa [F,time,γ,φ,z] using eq.trans (show γ 0 (0,z)=y by simpa [γ,φ,z] using gy)
  intro p
  let r:=p.1.val/L
  have rp:0≤r:=div_nonneg p.1.property lp.le
  let j:=⌊r⌋₊
  let u:unitInterval:=⟨r-j,sub_nonneg.mpr (Nat.floor_le rp),by linarith only [Nat.lt_floor_add_one r]⟩
  have exactr:(j:ℝ)+u.val=r:=by dsimp only [u];ring
  have hrs:((j:ℝ)+u.val)*L=p.1.val:=by rw [exactr];exact div_mul_cancel₀ _ lp.ne'
  have value:F p=G j (φ (u,p.2)):=by
    change H (time p.1,p.2)=_
    have eq:time p.1=⟨(j:ℝ)+u.val,add_nonneg j.cast_nonneg u.property.1⟩:=Subtype.ext exactr.symm
    rw [eq];exact records j u p.2
  obtain ⟨leaf,proj,pos,upper⟩:=(data j).2 _ (inK (u,p.2))
  rw [value]
  refine ⟨leaf,?_,pos,?_⟩
  · rw [proj,←Complex.exp_add]
    congr 2
    change ((u.val*L:ℝ):ℂ)+(p.2.val:ℂ)*I+(j:ℂ)*(L:ℂ)=(p.1.val:ℂ)+(p.2.val:ℂ)*I
    rw [←hrs]
    push_cast
    ring
  · have tab:‖φ (u,p.2)‖≤L+V:=by simpa only [mem_closedBall,dist_zero_right] using inK (u,p.2)
    have cmp:minimalGraphSeparationHarnackConstant^2*Real.exp (‖φ (u,p.2)‖/4) ≤ C:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [tab])) (sq_nonneg _)
    have powers:(Real.exp (L/2))^j ≤ Real.exp (p.1.val/2):=by
      rw [←Real.exp_nat_mul,Real.exp_le_exp,←hrs]
      nlinarith only [mul_nonneg u.property.1 lp.le]
    exact upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul cmp powers (by positivity) cp.le) low.1.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth
