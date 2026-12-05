import TwoAxisHelicoid.PaperADoubleTurnGenuineLogarithmicDiskGivesTwoStrictlyBracketingReturnsInTheSameBoundedPhysicalCylinder
import TwoAxisHelicoid.PaperEveryTransverseExponentialSectionOnTheOriginalCutEndIsAnEmbeddedPhysicalSheet
import TwoAxisHelicoid.PaperTheActualHorizontalProjectionIsALocalChartOnEveryTransverseMaterialSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Each far low material point can reach an actual zero of its axial
height within its very same transverse cylinder. The projected radius stays
fixed and the physical normal remains transverse along the entire component. -/
theorem every_far_low_original_material_point_is_connected_to_zero_axial_height_on_its_own_regular_projection_cylinder
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)(line:∀t:ℝ,t • m∈s.image)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu ∘ X
    let h:=fun p=>inner ℝ m (X p)
    ∃B>0,∃η>0,∀p:s.carrier,B≤‖P p‖→|h p|≤η*‖P p‖→
      let C:={q:s.carrier|‖P q‖=‖P p‖ ∧ |h q|≤‖P p‖}
      p∈C ∧ (∀q∈C,inner ℝ m (N q)≠0) ∧ ∃q∈connectedComponentIn C p,h q=0:=by
  intro X P h
  let D:=2*Real.pi+1
  have dn:0<D:=by dsimp [D];positivity
  have dt:2*Real.pi<D:=lt_add_one _
  let d:=Real.exp (-D)
  have dd:0<d:=Real.exp_pos _
  have d1:d≤1:=(Real.exp_le_exp.mpr (neg_nonpos.mpr dn.le)).trans_eq Real.exp_zero
  let Q:=concentrationPlaneProjection mu
  have iso(v:E3):‖fixedNormalProjection m v‖=‖Q v‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1.symm
  have ker(v:E3):Q v=0↔v∈range (fun t:ℝ=>t • m):=by
    constructor
    · intro eq
      have vanish:fixedNormalProjection m v=0:=norm_eq_zero.mp ((iso v).trans (eq ▸ norm_zero))
      rw [fixedNormalProjection_apply,projectedTangentVelocity] at vanish
      exact ⟨_,(sub_eq_zero.mp vanish).symm⟩
    · rintro ⟨t,rfl⟩;rw [map_smul,show Q m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero]
  have closedX:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have cp:Continuous P:=Q.continuous.comp closedX.continuous
  have ch:Continuous h:=continuous_const.inner closedX.continuous
  have embed:Injective (fun p:s.carrier=>(P p,h p)):=by
    intro u v eq
    have zer:Q (X u-X v)=0:=by rw [map_sub,show Q (X u)=Q (X v) from congrArg Prod.fst eq,sub_self]
    have horiz:=norm_eq_zero.mp ((iso _).trans (zer ▸ norm_zero))
    have axial:inner ℝ (X u-X v) m=0:=by rw [real_inner_comm,inner_sub_right,show inner ℝ m (X u)=inner ℝ m (X v) from congrArg Prod.snd eq,sub_self]
    rw [fixedNormalProjection_apply,projectedTangentVelocity,axial,zero_smul,sub_zero] at horiz
    exact closedX.injective (sub_eq_zero.mp horiz)
  obtain ⟨K,ck,inject⟩:=true_end_transverse_exponential_sections_over_arbitrary_connected_log_windows_are_injective s m (fun e=>by simp only [e,norm_zero,zero_ne_one] at mu) line Q Q.continuous ker
  obtain ⟨k,bound⟩:=(ck.image cp).isBounded.subset_closedBall (0:ℂ)
  obtain ⟨a,ap,disks⟩:=every_large_low_actual_seed_carries_a_whole_fixed_radius_logarithmic_projection_disk s N nc unit orth mu tilt D dn
  obtain ⟨b,bp,transverse⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s N nc unit orth mu
  let B:=max a (max b ((k+1)/d))
  refine ⟨B,ap.trans_le (le_max_left _ _),d/4,div_pos dd (by norm_num),?_⟩
  intro p far low C
  let r:=‖P p‖
  have ab:a≤r:=(le_max_left _ _).trans far
  have br:b≤r:=(le_max_left _ _).trans ((le_max_right _ _).trans far)
  have kr:k+1≤d*r:=by rw [mul_comm];exact (div_le_iff₀ dd).mp ((le_max_right _ _).trans ((le_max_right _ _).trans far))
  have rp:0<r:=ap.trans_le ab
  have pc:p∈C:=⟨rfl,low.trans (by change d/4*r≤r; nlinarith only [d1,rp.le,mul_le_mul_of_nonneg_right d1 rp.le])⟩
  have reg(q:s.carrier)(hq:q∈C):inner ℝ m (N q)≠0:=by
    have sz:‖fixedNormalProjection m (X q)‖=r:=(iso _).trans hq.1
    exact transverse r br q (by rw [sz];linarith) (by rw [sz];linarith) hq.2
  refine ⟨pc,reg,a_low_material_component_with_strict_two_sided_returns_meets_height_zero P h ch C p pc ?_ ?_⟩
  · let F:={q:s.carrier|P q=P p ∧ |h q|≤|h p| ∧ q∈C}
    have cF:IsClosed F:=(isClosed_eq cp continuous_const).inter ((isClosed_le ch.abs continuous_const).inter
      ((isClosed_eq cp.norm continuous_const).inter (isClosed_le ch.abs continuous_const)))
    have bounded:F⊆X ⁻¹' closedBall 0 (2*r):=by
      intro q hq
      have dec:fixedNormalProjection m (X q)+inner ℝ (X q) m • m=X q:=by rw [fixedNormalProjection_apply,projectedTangentVelocity,sub_add_cancel]
      have tri:=norm_add_le (fixedNormalProjection m (X q)) (inner ℝ (X q) m • m)
      rw [dec,iso,norm_smul,Real.norm_eq_abs,mu,mul_one,real_inner_comm] at tri
      change ‖X q‖≤‖P q‖+|h q| at tri
      exact mem_closedBall_zero_iff.mpr (by linarith only [tri,hq.2.2.1,hq.2.2.2])
    have compact: IsCompact F:=(closedX.isProperMap.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset cF bounded
    have small:(P '' F).Finite:=(finite_singleton (P p)).subset (by rintro _ ⟨q,hq,rfl⟩;exact hq.1)
    exact compact.finite ((loc.mono (fun q hq=>reg q hq.2.2)).isDiscrete_of_image small.isDiscrete)
  · intro q eq lower hq
    have sz:‖P q‖=r:=congrArg norm eq
    obtain ⟨G,g0,law⟩:=disks q (sz ▸ ab) (by change |h q|≤d/4*‖P q‖;rw [sz];exact lower.trans low)
    let V:=closedBall (0:ℂ) D
    have free(w:V):G w∉K:=by
      intro wk
      have bad:=mem_closedBall_zero_iff.mp (bound (mem_image_of_mem P wk))
      change ‖P (G w)‖≤k at bad
      have pp:P (G w)=exp w.val*P q:=(law w).1
      rw [pp,norm_mul,Complex.norm_exp,sz] at bad
      have re:-D≤w.val.re:=by linarith only [neg_abs_le w.val.re,(abs_re_le_norm w.val).trans (mem_closedBall_zero_iff.mp w.property)]
      have ge:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr re) rp.le
      linarith only [bad,ge,kr]
    have pcV:IsPathConnected V:=(convex_closedBall (0:ℂ) D).isPathConnected ⟨0,mem_closedBall_self dn.le⟩
    have gi:= (inject V pcV G (P q) (norm_pos_iff.mp (sz ▸ rp)) free (fun w=>(law w).1)).1
    have start(w:V)(we:(w:ℂ)=0):G w=q:=by have eq':w=⟨0,mem_closedBall_self dn.le⟩:=Subtype.ext we;exact eq' ▸ g0
    obtain ⟨u,v,uc,vc,pu,pv,below,above⟩:=a_true_logarithmic_disk_of_radius_greater_than_two_pi_has_bracketing_returns_in_its_original_low_cylinder P h ch embed q dt G gi start (H:=r) (fun w=>⟨(law w).1,(show |h (G w)|≤d*‖P q‖ from (law w).2).trans (by rw [sz];exact mul_le_of_le_one_left rp.le d1)⟩)
    have same:{x:s.carrier|‖P x‖=‖P q‖ ∧ |h x|≤r}=C:=by rw [sz]
    exact ⟨u,v,same ▸ uc,same ▸ vc,pu.trans eq,pv.trans eq,below,above⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_far_low_original_material_point_is_connected_to_zero_axial_height_on_its_own_regular_projection_cylinder
