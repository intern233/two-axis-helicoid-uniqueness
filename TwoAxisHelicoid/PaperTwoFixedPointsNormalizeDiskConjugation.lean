import TwoAxisHelicoid.ThirdAxisDiskFixed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric
open scoped ComplexConjugate Topology

/-- With two distinct fixed points, an antiholomorphic self-map of the
disk is the ordinary reflection in a holomorphically normalized diameter.
The first marked point becomes zero and the second has positive real
coordinate. Both parameter changes preserve the full unit disk. -/
theorem two_fixed_points_normalize_an_antiholomorphic_disk_to_conjugation
    {F:ℂ→ℂ}(fm:MapsTo F complexUnitDisk complexUnitDisk)
    (anti:AnalyticOnNhd ℂ (F ∘ conj) complexUnitDisk)
    {u v:ℂ}(hu:u∈complexUnitDisk)(hv:v∈complexUnitDisk)(uv:u≠v)(fu:F u=u)(fv:F v=v):
    ∃P Q:ℂ→ℂ,MapsTo P complexUnitDisk complexUnitDisk ∧ MapsTo Q complexUnitDisk complexUnitDisk ∧
      AnalyticOnNhd ℂ P complexUnitDisk ∧ AnalyticOnNhd ℂ Q complexUnitDisk ∧
      (∀z∈complexUnitDisk,Q (P z)=z ∧ P (Q z)=z) ∧
      P 0=u ∧ (∃r∈Ioo (0:ℝ) 1,P (r:ℂ)=v) ∧
      ∀z∈complexUnitDisk,F (P z)=P (conj z):=by
  let w:=diskMobius u v
  have hw:w∈complexUnitDisk:=diskMobius_mapsTo hu hv
  have wn:w≠0:=by
    intro h
    have h':v-u=0:=(div_eq_zero_iff.mp h).resolve_right (diskMobius_den_ne hu hv)
    exact uv (sub_eq_zero.mp h').symm
  have wnorm:=norm_pos_iff.mpr wn
  have wm:‖w‖<1:=by simpa using hw
  let n:ℂ:=w/(‖w‖:ℂ)
  have nn:‖n‖=1:=by simp [n,wn]
  have nz:n≠0:=fun z=>by simp [z] at nn
  have nc:∀z∈complexUnitDisk,n*z∈complexUnitDisk:=by intro z hz;simpa only [complexUnitDisk,mem_ball,dist_zero_right,norm_mul,nn,one_mul] using hz
  have ni:∀z∈complexUnitDisk,n⁻¹*z∈complexUnitDisk:=by intro z hz;simpa only [complexUnitDisk,mem_ball,dist_zero_right,norm_mul,norm_inv,nn,inv_one,one_mul] using hz
  have cc{z:ℂ}(hz:z∈complexUnitDisk):conj z∈complexUnitDisk:=by simpa using hz
  let P:=fun z=>diskMobius (-u) (n*z)
  let Q:=fun z=>n⁻¹*diskMobius u z
  have pm:MapsTo P complexUnitDisk complexUnitDisk:=fun z hz=>diskMobius_mapsTo (diskMobius_neg_mem hu) (nc z hz)
  have qm:MapsTo Q complexUnitDisk complexUnitDisk:=fun z hz=>ni _ (diskMobius_mapsTo hu hz)
  have pa:AnalyticOnNhd ℂ P complexUnitDisk:=fun z hz=>(diskMobius_analyticAt (diskMobius_neg_mem hu) (nc z hz)).comp (analyticAt_const.mul analyticAt_id)
  have qa:AnalyticOnNhd ℂ Q complexUnitDisk:=fun z hz=>analyticAt_const.mul (diskMobius_analyticAt hu hz)
  have inverse(z:ℂ)(hz:z∈complexUnitDisk):Q (P z)=z ∧ P (Q z)=z:=by
    have e:=diskMobius_inverse (diskMobius_neg_mem hu) (nc z hz)
    rw [neg_neg] at e
    constructor
    · dsimp only [P,Q];rw [e,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    · dsimp only [P,Q];rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul,diskMobius_inverse hu hz]
  have p0:P 0=u:=by simp [P,diskMobius]
  have pr:P (‖w‖:ℂ)=v:=by
    dsimp only [P,n]
    rw [div_mul_cancel₀ _ (by exact_mod_cast wnorm.ne' : (‖w‖:ℂ)≠0),diskMobius_inverse hu hv]
  have rr:(‖w‖:ℂ)∈complexUnitDisk:=by simpa using wm
  have pconj(z:ℂ):conj (P (conj z))=diskMobius (-(conj u)) ((conj n)*z):=by simp [P,diskMobius]
  have pmbar:MapsTo (fun z=>conj (P (conj z))) complexUnitDisk complexUnitDisk:=fun z hz=>cc (pm (cc hz))
  have pabar:AnalyticOnNhd ℂ (fun z=>conj (P (conj z))) complexUnitDisk:=by
    rw [show (fun z=>conj (P (conj z)))=fun z=>diskMobius (-(conj u)) ((conj n)*z) from funext pconj]
    intro z hz
    exact (diskMobius_analyticAt (diskMobius_neg_mem (cc hu))
      (by simpa only [complexUnitDisk,mem_ball,dist_zero_right,norm_mul,norm_conj,nn,one_mul] using hz)).comp (analyticAt_const.mul analyticAt_id)
  let B:=fun z=>Q (F (P (conj z)))
  have bm:MapsTo B complexUnitDisk complexUnitDisk:=fun z hz=>qm (fm (pm (cc hz)))
  have ba:AnalyticOnNhd ℂ B complexUnitDisk:=by
    intro z hz
    have h:AnalyticAt ℂ (fun x=>F (P (conj x))) z:=by
      have mixed:=(anti _ (pmbar hz)).comp (f:=fun x=>conj (P (conj x))) (pabar z hz)
      simpa only [Function.comp_def,starRingEnd_self_apply] using mixed
    exact (qa _ (fm (pm (cc hz)))).comp (f:=fun x=>F (P (conj x))) h
  have zero:(0:ℂ)∈complexUnitDisk:=by simp
  have b0:B 0=0:=by dsimp only [B];rw [map_zero,p0,fu,←p0,(inverse 0 zero).1]
  have br:B (‖w‖:ℂ)=(‖w‖:ℂ):=by dsimp only [B];rw [conj_ofReal,pr,fv,←pr,(inverse _ rr).1]
  have rn:(‖w‖:ℂ)≠0:=by exact_mod_cast wnorm.ne'
  have slope:‖dslope B 0 (‖w‖:ℂ)‖=(1:ℝ)/1:=by
    rw [dslope_of_ne _ rn,slope_def_field,b0,sub_zero,sub_zero,norm_div,br,div_self (norm_ne_zero_iff.mpr rn)]
    norm_num
  obtain ⟨k,_,form⟩:=Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    ba.differentiableOn (fun z hz=>by rw [b0];exact ball_subset_closedBall (bm hz)) ⟨_,rr,slope⟩
  have bk(z:ℂ)(hz:z∈complexUnitDisk):B z=z*k:=by simpa only [b0,sub_zero,zero_add,smul_eq_mul] using form hz
  have k1:k=1:=mul_left_cancel₀ rn (((bk _ rr).symm.trans br).trans (mul_one _).symm)
  refine ⟨P,Q,pm,qm,pa,qa,inverse,p0,⟨‖w‖,⟨wnorm,wm⟩,pr⟩,?_⟩
  intro z hz
  have idB:=bk (conj z) (cc hz)
  change Q (F (P (conj (conj z))))=conj z*k at idB
  rw [starRingEnd_self_apply,k1,mul_one] at idB
  exact ((inverse _ (fm (pm hz))).2).symm.trans (congrArg P idB)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_fixed_points_normalize_an_antiholomorphic_disk_to_conjugation
