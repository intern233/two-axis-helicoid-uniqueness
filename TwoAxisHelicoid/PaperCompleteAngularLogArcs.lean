import TwoAxisHelicoid.PaperContinueAngularLogArcs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter Complex
open scoped Topology

/-- Uniform two-sided quarter-angle arcs give a single continuous
unwrapped log-polar curve, defined for every real angle. -/
theorem continue_full_angular_log_arcs {M:Type*}[TopologicalSpace M](P:M→ℂ)
    (step:∀y:M,
      let J:=Icc (-(1/4):ℝ) (1/4)
      ∃f:C(J,ℝ×M),f ⟨0,by constructor <;> norm_num⟩=(0,y) ∧
        ∀t:J,P (f t).2=Complex.exp (⟨(f t).1,(t:ℝ)⟩:ℂ)*P y)
    (y:M):∃F:C(ℝ,ℝ×M),F 0=(0,y) ∧ ∀t:ℝ,P (F t).2=Complex.exp (⟨(F t).1,t⟩:ℂ)*P y:=by
  let J:=Icc (-(1/4):ℝ) (1/4)
  have get(b:ℝ)(hb:|b|≤1/4):∃F:C(Ici (0:ℝ),ℝ×M),F ⟨0,by simp⟩=(0,y) ∧
      ∀t:Ici (0:ℝ),P (F t).2=Complex.exp ((((F t).1):ℂ)+((b*(t:ℝ):ℝ):ℂ)*I)*P y:=by
    apply continue_positive_angular_log_arcs P b _ y
    intro q
    obtain ⟨f,f0,pr⟩:=step q
    have jb(t:unitInterval):|b*(t:ℝ)|≤1/4:=by
      rw [abs_mul,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) t.2.2).trans hb
    let j(t:unitInterval):J:=⟨b*(t:ℝ),abs_le.mp (jb t)⟩
    have cj:Continuous j:=(continuous_const.mul continuous_subtype_val).subtype_mk _
    let g:C(unitInterval,ℝ×M):=⟨f ∘ j,f.continuous.comp cj⟩
    refine ⟨g,?_,?_⟩
    · change f (j 0)=_
      rw [show j 0=⟨0,by constructor <;> norm_num⟩ from Subtype.ext (by simp [j]),f0]
    · intro t
      change P (f (j t)).2=_
      rw [pr]
      congr 2
      apply Complex.ext <;> simp [g,j]
  obtain ⟨pos,p0,ps⟩:=get (1/4) (by norm_num)
  obtain ⟨neg,n0,ns⟩:=get (-(1/4)) (by norm_num)
  let a(t:ℝ):Ici (0:ℝ):=⟨max 0 (4*t),show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩
  let b(t:ℝ):Ici (0:ℝ):=⟨max 0 (-(4*t)),show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩
  have ca:Continuous a:=(continuous_const.max (continuous_const.mul continuous_id)).subtype_mk _
  have cb:Continuous b:=(continuous_const.max (continuous_const.mul continuous_id).neg).subtype_mk _
  let f(t:ℝ):=if t≤0 then neg (b t) else pos (a t)
  have cf:Continuous f:=(neg.continuous.comp cb).if_le (pos.continuous.comp ca) continuous_id continuous_const
    (fun t eq=>by change t=0 at eq;subst t;change neg (b 0)=pos (a 0);simpa [a,b] using n0.trans p0.symm)
  refine ⟨⟨f,cf⟩,?_,?_⟩
  · simpa [f,b] using n0
  · intro t
    by_cases h:t≤0
    · change P (f t).2=Complex.exp (⟨(f t).1,t⟩:ℂ)*P y
      rw [show f t=neg (b t) from by simp [f,h],ns]
      congr 2
      change (((neg (b t)).1):ℂ)+((-(1/4:ℝ)*(max 0 (-(4*t))):ℝ):ℂ)*I=_
      rw [max_eq_right (by linarith : 0≤-(4*t)),show -(1/4:ℝ)* -(4*t)=t by ring]
      apply Complex.ext <;> simp
    · change P (f t).2=Complex.exp (⟨(f t).1,t⟩:ℂ)*P y
      rw [show f t=pos (a t) from by simp [f,h],ps]
      congr 2
      change (((pos (a t)).1):ℂ)+(((1/4:ℝ)*(max 0 (4*t)):ℝ):ℂ)*I=_
      rw [max_eq_right (by linarith : 0≤4*t),show (1/4:ℝ)*(4*t)=t by ring]
      apply Complex.ext <;> simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continue_full_angular_log_arcs
