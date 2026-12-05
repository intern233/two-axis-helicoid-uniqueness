import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneFixedPlaneDirectionAtAllScalesAndItsEntireCentralPlaneIsPhysicallySampledInBothPositionAndNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- Peak selection for a radial tail. In outward directions the normalized
profiles are uniformly bounded, while inward they can grow at most at the
prescribed power of the radius ratio. The marked weighted values diverge. -/
theorem failure_of_a_subcritical_radial_decay_bound_selects_deep_positive_physical_marks_having_one_forward_bound_and_an_inward_exponential_bound_at_the_same_rate
    (b:ℝ→ℝ){B β:ℝ}(bp:0<β)(nn:∀x≥0,0≤b x)(cap:∀x≥0,b x≤B)
    (bad:¬BddAbove ((fun x:ℝ=>b x*Real.exp (β*x)) '' Ici 0)):
    ∃x:ℕ→ℝ,(∀i,0≤x i ∧ 0<b (x i)) ∧ Tendsto x atTop atTop ∧
      Tendsto (fun i=>b (x i)*Real.exp (β*x i)) atTop atTop ∧
      ∀(i:ℕ)(y:ℝ),0≤y→b y≤2*b (x i)*Real.exp (β*max (x i-y) 0):=by
  classical
  have unb(t:ℝ):∃s≥0,t<b s*Real.exp (β*s):=by
    by_contra! neg
    exact bad ⟨t,by rintro _ ⟨s,sp,rfl⟩;exact neg s sp⟩
  choose s sn hits using fun i:ℕ=>unb (2*((i:ℝ)+1))
  let f(i:ℕ)(y:ℝ):=b y*Real.exp (-(β*max (s i-y) 0))
  have large(i:ℕ):0<b (s i):=by by_contra! h;have q:=mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos (β*s i)).le;linarith only [hits i,q,Nat.cast_nonneg (α:=ℝ) i]
  have peak(i:ℕ):∃y≥0,b (s i)/2<f i y ∧ ∀z≥0,f i z≤2*f i y:=by
    let A:=f i '' Ici 0
    have capA:BddAbove A:=by
      refine ⟨B,?_⟩
      rintro _ ⟨z,zp,rfl⟩
      exact (mul_le_of_le_one_right (nn z zp) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg bp.le (le_max_right ..))))).trans (cap z zp)
    have mem:b (s i)∈A:=⟨s i,sn i,by simp [f]⟩
    have maxp:0<sSup A:=(large i).trans_le (le_csSup capA mem)
    obtain ⟨v,⟨y,yp,rfl⟩,near⟩:=exists_lt_of_lt_csSup ⟨_,mem⟩ (show sSup A/2<sSup A by linarith only [maxp])
    exact ⟨y,yp,lt_of_le_of_lt (div_le_div_of_nonneg_right (le_csSup capA mem) (by norm_num)) near,fun z zp=>(le_csSup capA (show f i z∈A from ⟨z,zp,rfl⟩)).trans (by linarith only [near])⟩
  choose x xp mark upper using peak
  have positive(i:ℕ):0<b (x i):=by
    have h:0<f i (x i):=(half_pos (large i)).trans (mark i)
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  have weighted(i:ℕ):(i:ℝ)+1<b (x i)*Real.exp (β*x i):=by
    have ex:s i-max (s i-x i) 0≤x i:=by linarith only [le_max_left (s i-x i) 0]
    have grow:Real.exp (β*(s i-max (s i-x i) 0))≤Real.exp (β*x i):=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ex bp.le)
    have h:=mul_lt_mul_of_pos_right (mark i) (Real.exp_pos (β*s i))
    dsimp only [f] at h
    rw [mul_assoc,←Real.exp_add,show -(β*max (s i-x i) 0)+β*s i=β*(s i-max (s i-x i) 0) by ring] at h
    nlinarith only [hits i,h,mul_le_mul_of_nonneg_left grow (positive i).le]
  have diverge:Tendsto (fun i=>b (x i)*Real.exp (β*x i)) atTop atTop:=tendsto_atTop_mono (fun i=>(weighted i).le.trans' (by linarith)) tendsto_natCast_atTop_atTop
  refine ⟨x,fun i=>⟨xp i,positive i⟩,?_,diverge,?_⟩
  · apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [diverge.eventually_gt_atTop (B*Real.exp (β*t))] with i hi
    by_contra! h
    have le:=mul_le_mul (cap (x i) (xp i)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le bp.le)) (Real.exp_pos _).le ((positive i).le.trans (cap _ (xp i)))
    exact hi.not_ge le
  · intro i y yp
    have one:=le_max_left (s i-x i) 0
    have two:=le_max_left (x i-y) 0
    have a : max (s i-y) 0 ≤ max (s i-x i) 0 + max (x i-y) 0 := max_le (by linarith only [one,two]) (add_nonneg (le_max_right ..) (le_max_right ..))
    have h:=upper i y yp
    dsimp only [f] at h
    have m:=mul_le_mul_of_nonneg_right h (Real.exp_pos (β*max (s i-y) 0)).le
    have eq:b y*Real.exp (-(β*max (s i-y) 0))*Real.exp (β*max (s i-y) 0)=b y:=by rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    rw [eq] at m
    calc
      _≤2*(b (x i)*Real.exp (-(β*max (s i-x i) 0)))*Real.exp (β*max (s i-y) 0):=m
      _=2*b (x i)*Real.exp (β*(max (s i-y) 0-max (s i-x i) 0)):=by rw [mul_assoc 2, mul_assoc (b (x i)),←Real.exp_add,show -(β*max (s i-x i) 0)+β*max (s i-y) 0=β*(max (s i-y) 0-max (s i-x i) 0) by ring];ring
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [a]) bp.le)) (mul_nonneg (by norm_num) (positive i).le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_a_subcritical_radial_decay_bound_selects_deep_positive_physical_marks_having_one_forward_bound_and_an_inward_exponential_bound_at_the_same_rate
