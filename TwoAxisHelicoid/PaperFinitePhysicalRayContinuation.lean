import TwoAxisHelicoid.PaperUniformPhysicalProjectionInverseDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
theorem real_uniform_right_steps_reach_one {S:Set ℝ} {d:ℝ} (dp:0<d) (initial:0∈S)
    (step:∀t∈S,0≤t→t<1→min 1 (t+d)∈S):1∈S:=by
  have get(m:ℕ):min 1 ((m:ℝ)*d)∈S:=by
    induction m with
    | zero=>simpa using initial
    | succ m ih=>
      rw [Nat.cast_succ,add_mul,one_mul]
      by_cases high:1≤(m:ℝ)*d
      · rw [min_eq_left high] at ih
        rwa [min_eq_left (by linarith)]
      · have low: (m:ℝ)*d<1:=lt_of_not_ge high
        rw [min_eq_right low.le] at ih
        exact step _ ih (by positivity) low
  obtain ⟨m,large⟩:=exists_nat_gt (1/d)
  have bound:1≤(m:ℝ)*d:=((div_lt_iff₀ dp).mp large).le
  simpa only [min_eq_left bound] using get m

/-- A finite subdivision builds a genuine radial lift whenever all candidate prefix
endpoints have inverse disks of one positive radius with the same physical speed bound. -/
theorem physical_ray_lift_from_uniform_guarded_inverse_disks
    {M E F:Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
    (G:M→E) (X:M→F) (U K:Set M) (p:M) (inside:p∈U) (v:E) {C r:ℝ} (rad:0<r)
    (guard:∀t∈Icc (0:ℝ) 1,∀q:M,G q=G p+t • v→dist (X q) (X p)≤C*(t*‖v‖)→q∈K)
    (disks:∀q∈K,Nonempty (PhysicalProjectionInverseDisk G X U C q r)):
    ∃f:unitInterval→U,Continuous f ∧ (f 0:M)=p ∧ ∀t,G (f t)=G p+(t:ℝ) • v:=by
  let L:=fun t:ℝ=>G p+t • v
  have speed(u t:ℝ)(le:t≤u):dist (L u) (L t)=(u-t)*‖v‖:=by
    change dist (G p+u • v) (G p+t • v)=_
    rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr le)]
  let S:=fun b:ℝ=>∃f:ℝ→M,ContinuousOn f (Icc 0 b) ∧ f 0=p ∧
    ∀t∈Icc (0:ℝ) b,f t∈U ∧ G (f t)=L t ∧ dist (X (f t)) (X p)≤C*(t*‖v‖)
  have initial:S 0:=by
    refine ⟨fun _=>p,continuousOn_const,rfl,?_⟩
    intro t ht
    have t0:t=0:=le_antisymm ht.2 ht.1
    subst t;simpa only [L,zero_smul,add_zero,dist_self,zero_mul,mul_zero,le_rfl,true_and,and_true] using inside
  let d:=r/(2*(‖v‖+1))
  have dp:0<d:=by dsimp [d];positivity
  have cap:d*‖v‖<r:=by
    have eq:d*(2*(‖v‖+1))=r:=div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,dp,mul_nonneg dp.le (norm_nonneg v)]
  have end₀:S 1:=by
    apply real_uniform_right_steps_reach_one (S:=S) dp initial
    intro t ht tn t1
    obtain ⟨f,cf,start,all⟩:=ht
    have atT:=all t ⟨tn,le_rfl⟩
    obtain ⟨D⟩:=disks (f t) (guard t ⟨tn,t1.le⟩ (f t) atT.2.1 atT.2.2)
    let b:=min 1 (t+d)
    have tb:t≤b:=le_min t1.le (by linarith)
    let tail:=D.sectionMap ∘ L
    have domain:MapsTo L (Icc t b) (ball (G (f t)) r):=by
      intro u hu
      apply mem_ball.mpr
      rw [atT.2.1,speed u t hu.1]
      have end':u≤t+d:=hu.2.trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right (by linarith: u-t≤d) (norm_nonneg _)).trans_lt cap
    have eq:tail t=f t:=by change D.sectionMap (L t)=_;rw [←atT.2.1,D.center]
    have tailc:ContinuousOn tail (Icc t b):=D.continuous.comp (by dsimp [L];fun_prop) domain
    let f':=fun u:ℝ=>if u≤t then f u else tail u
    have left(u:ℝ)(le:u≤t):f' u=f u:=ite_eq_left le
    have right(u:ℝ)(le:t≤u):f' u=tail u:=by
      rcases le.eq_or_lt with same|lt
      · subst u;exact (left _ le_rfl).trans eq.symm
      · exact ite_eq_right (not_le.mpr lt)
    have cf₁:ContinuousOn f' (Icc 0 t):=cf.congr fun u hu=>left u hu.2
    have cf₂:ContinuousOn f' (Icc t b):=tailc.congr fun u hu=>right u hu.1
    refine ⟨f',(cf₁.union_of_isClosed cf₂ isClosed_Icc isClosed_Icc).mono ?_,(left 0 tn).trans start,?_⟩
    · intro u hu
      rcases le_total u t with le|le
      · exact Or.inl ⟨hu.1,le⟩
      · exact Or.inr ⟨le,hu.2⟩
    · intro u hu
      rcases le_total u t with le|le
      · rw [left u le];exact all u ⟨hu.1,le⟩
      · rw [right u le]
        have h:=domain (show u∈Icc t b from ⟨le,hu.2⟩)
        have ht:=domain (show t∈Icc t b from ⟨le_rfl,tb⟩)
        refine ⟨D.inside _ h,D.rightInverse _ h,?_⟩
        have bd:D.sectionMap (L t)=f t:=eq
        have sp:=D.speed _ h _ ht
        rw [bd,speed u t le] at sp
        change dist (X (D.sectionMap (L u))) (X p)≤_
        linarith only [dist_triangle (X (D.sectionMap (L u))) (X (f t)) (X p),sp,atT.2.2]
  obtain ⟨f,cf,base,all⟩:=end₀
  let h:=fun t:unitInterval=>(⟨f t.val,(all t.val t.property).1⟩:U)
  refine ⟨h,?_,base,fun t=>(all t.val t.property).2.1⟩
  exact (continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_ray_lift_from_uniform_guarded_inverse_disks
