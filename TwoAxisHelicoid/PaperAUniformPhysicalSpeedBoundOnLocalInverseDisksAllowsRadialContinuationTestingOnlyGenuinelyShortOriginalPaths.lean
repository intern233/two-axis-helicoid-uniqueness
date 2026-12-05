import TwoAxisHelicoid.PaperFinitePhysicalRayContinuation
import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology NNReal
/-- A radial lift only tests inverse disks at material points on the specified
open sheet. Other sheets may have arbitrarily different projection behavior. -/
theorem an_inverse_projection_ray_can_be_guarded_by_short_actual_surface_paths_instead_of_extrinsic_distance
    {M E:Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:M→E) (X:M→E3) (U K:Set M) (p:M) (inside:p∈U) (v:E) {C r:ℝ} (cp:0≤C) (rad:0<r)
    (guard:∀t∈Icc (0:ℝ) 1,∀q∈U,G q=G p+t • v→HasShortPhysicalPath X p q (C*(t*‖v‖))→q∈K)
    (disks:∀q∈K,Nonempty (PhysicalProjectionInverseDisk G X U C q r)):
    ∃f:unitInterval→U,Continuous f ∧ (f 0:M)=p ∧ ∀t,G (f t)=G p+(t:ℝ) • v:=by
  let L:=fun t:ℝ=>G p+t • v
  have speed(u t:ℝ)(le:t≤u):dist (L u) (L t)=(u-t)*‖v‖:=by
    change dist (G p+u • v) (G p+t • v)=_
    rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr le)]
  let S:=fun b:ℝ=>∃f:ℝ→M,ContinuousOn f (Icc 0 b) ∧ f 0=p ∧
    (∀t∈Icc (0:ℝ) b,f t∈U ∧ G (f t)=L t) ∧
      ∀u∈Icc (0:ℝ) b,∀w∈Icc (0:ℝ) b,w≤u → dist (X (f u)) (X (f w))≤C*((u-w)*‖v‖)
  have initial:S 0:=by
    refine ⟨fun _=>p,continuousOn_const,rfl,?_,?_⟩
    · intro t ht
      have t0:t=0:=le_antisymm ht.2 ht.1
      subst t;simpa only [L,zero_smul,add_zero,and_true] using inside
    · intro u hu w hw wu
      rw [dist_self]
      exact mul_nonneg cp (mul_nonneg (sub_nonneg.mpr wu) (norm_nonneg v))
  let d:=r/(2*(‖v‖+1))
  have dp:0<d:=by dsimp [d];positivity
  have cap:d*‖v‖<r:=by
    have eq:d*(2*(‖v‖+1))=r:=div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,dp,mul_nonneg dp.le (norm_nonneg v)]
  have end₀:S 1:=by
    apply real_uniform_right_steps_reach_one (S:=S) dp initial
    intro t ht tn t1
    obtain ⟨f,cf,start,all,lip⟩:=ht
    have atT:=all t ⟨tn,le_rfl⟩
    let u:=fun j:unitInterval=>t*(j:ℝ)
    have hu(j:unitInterval):u j∈Icc 0 t:=⟨mul_nonneg tn j.property.1,mul_le_of_le_one_right tn j.property.2⟩
    let γ:Path p (f t):=⟨⟨f ∘ u,cf.comp_continuous (by dsimp [u];fun_prop) hu⟩,by simpa [u] using start,by simp [u]⟩
    have short:HasShortPhysicalPath X p (f t) (C*(t*‖v‖)):=by
      let K':ℝ≥0:=⟨C*(t*‖v‖),mul_nonneg cp (mul_nonneg tn (norm_nonneg _))⟩
      refine ⟨γ,K',le_rfl,LipschitzWith.of_dist_le_mul ?_⟩
      have ord(j k:unitInterval)(jk:j≤k):dist (X (f (u k))) (X (f (u j)))≤(K':ℝ)*dist k j:=by
        have order:u j≤u k:=mul_le_mul_of_nonneg_left (show (j:ℝ)≤k from jk) tn
        have h:=lip _ (hu k) _ (hu j) order
        change dist (X (f (u k))) (X (f (u j)))≤C*(t*‖v‖)*dist (k:ℝ) (j:ℝ)
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (j:ℝ)≤k from jk))]
        dsimp only [u] at h
        linarith only [h]
      intro j k
      change dist (X (f (u j))) (X (f (u k)))≤(K':ℝ)*dist j k
      rcases le_total k j with h|h
      · exact ord k j h
      · rw [dist_comm,dist_comm j k];exact ord j k h
    obtain ⟨D⟩:=disks (f t) (guard t ⟨tn,t1.le⟩ (f t) atT.1 atT.2 short)
    let b:=min 1 (t+d)
    have tb:t≤b:=le_min t1.le (by linarith)
    let tail:=D.sectionMap ∘ L
    have domain:MapsTo L (Icc t b) (ball (G (f t)) r):=by
      intro u hu
      apply mem_ball.mpr
      rw [atT.2,speed u t hu.1]
      have end':u≤t+d:=hu.2.trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right (by linarith: u-t≤d) (norm_nonneg _)).trans_lt cap
    have eq:tail t=f t:=by change D.sectionMap (L t)=_;rw [←atT.2,D.center]
    have tailc:ContinuousOn tail (Icc t b):=D.continuous.comp (by dsimp [L];fun_prop) domain
    let f':=fun u:ℝ=>if u≤t then f u else tail u
    have left(u:ℝ)(le:u≤t):f' u=f u:=ite_eq_left le
    have right(u:ℝ)(le:t≤u):f' u=tail u:=by
      rcases le.eq_or_lt with same|lt
      · subst u;exact (left _ le_rfl).trans eq.symm
      · exact ite_eq_right (not_le.mpr lt)
    have cf₁:ContinuousOn f' (Icc 0 t):=cf.congr fun u hu=>left u hu.2
    have cf₂:ContinuousOn f' (Icc t b):=tailc.congr fun u hu=>right u hu.1
    refine ⟨f',(cf₁.union_of_isClosed cf₂ isClosed_Icc isClosed_Icc).mono ?_,(left 0 tn).trans start,?_,?_⟩
    · intro u hu
      rcases le_total u t with le|le
      · exact Or.inl ⟨hu.1,le⟩
      · exact Or.inr ⟨le,hu.2⟩
    · intro u hu
      rcases le_total u t with le|le
      · rw [left u le];exact all u ⟨hu.1,le⟩
      · rw [right u le]
        have h:=domain (show u∈Icc t b from ⟨le,hu.2⟩)
        exact ⟨D.inside _ h,D.rightInverse _ h⟩
    · intro u hu w hw wu
      have latter(y:ℝ)(yb:y∈Icc t b)(x:ℝ)(xb:x∈Icc t b)(xy:x≤y):
          dist (X (f' y)) (X (f' x))≤C*((y-x)*‖v‖):=by
        rw [right y yb.1,right x xb.1]
        exact (speed y x xy) ▸ D.speed _ (domain yb) _ (domain xb)
      by_cases before:u≤t
      · rw [left u before,left w (wu.trans before)]
        exact lip u ⟨hu.1,before⟩ w ⟨hw.1,wu.trans before⟩ wu
      by_cases after:t≤w
      · exact latter u ⟨after.trans wu,hu.2⟩ w ⟨after,hw.2⟩ wu
      have ut:t≤u:=(lt_of_not_ge before).le
      have wt:w≤t:=(lt_of_not_ge after).le
      have first:=lip t ⟨tn,le_rfl⟩ w ⟨hw.1,wt⟩ wt
      have second:=latter u ⟨ut,hu.2⟩ t ⟨le_rfl,tb⟩ ut
      rw [left t le_rfl] at second
      rw [left w wt]
      linarith only [dist_triangle (X (f' u)) (X (f t)) (X (f w)),first,second]
  obtain ⟨f,cf,base,all,_⟩:=end₀
  let h:=fun t:unitInterval=>(⟨f t.val,(all t.val t.property).1⟩:U)
  refine ⟨h,?_,base,fun t=>(all t.val t.property).2⟩
  exact (continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_inverse_projection_ray_can_be_guarded_by_short_actual_surface_paths_instead_of_extrinsic_distance
