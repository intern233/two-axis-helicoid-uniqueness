import TwoAxisHelicoid.PaperFilledLeafPlaqueNoncrossing
import TwoAxisHelicoid.PaperCoincidentPlaqueZeroSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

private theorem one_strict_sign_on_connected_set {T:Type*} [TopologicalSpace T] {U:Set T}
    (conn:IsPreconnected U) {g:T→ℝ} (cont:ContinuousOn g U) (nz:∀ q∈U,g q≠0) :
    ∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀ q∈U,0<σ*g q := by
  let _:=Subtype.preconnectedSpace conn
  let f:U→ℝ:=fun p=>g p.val
  have e:{p|f p=0}=∅:=Set.eq_empty_iff_forall_notMem.mpr (fun p=>nz p.val p.property)
  have zeroOpen:IsOpen {p|f p=0}:=e ▸ isOpen_empty
  rcases sign_trichotomy_of_locally_open_zeros f (continuousOn_iff_continuous_domRestrict.mp cont) zeroOpen with neg|eq|pos
  · exact ⟨-1,Or.inr rfl,fun p h=>by simpa [f] using neg ⟨p,h⟩⟩
  · exact ⟨1,Or.inl rfl,fun p h=>False.elim (nz p h (eq ⟨p,h⟩))⟩
  · exact ⟨1,Or.inl rfl,fun p h=>by simpa [f] using pos ⟨p,h⟩⟩

/-- A continuous function whose zero germ is the coordinate hyperplane
and which takes both signs arbitrarily near the center distinguishes the
same two sides as the first coordinate, up to one choice of orientation. -/
theorem oriented_sides_of_hyperplane_zero_germ (g:ℝ × ℂ→ℝ)
    (regular:∀ᶠ p in 𝓝 (0:ℝ × ℂ),ContinuousAt g p ∧ (g p=0 ↔ p.1=0))
    (pos:∃ᶠ p in 𝓝 (0:ℝ × ℂ),0<g p) (neg:∃ᶠ p in 𝓝 (0:ℝ × ℂ),g p<0) :
    ∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℂ),p.1≠0 → 0<σ*p.1*g p := by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp regular
  let U:Set (ℝ × ℂ):=ball (0:ℝ × ℂ) r
  let P:Set (ℝ × ℂ):=Ioo (0:ℝ) r ×ˢ ball (0:ℂ) r
  let N:Set (ℝ × ℂ):=Ioo (-r) (0:ℝ) ×ˢ ball (0:ℂ) r
  have split (p:ℝ × ℂ):p∈U ↔ |p.1|<r ∧ p.2∈ball (0:ℂ) r:=by
    rw [show U=ball (0:ℝ × ℂ) r from rfl,mem_ball_zero_iff,Prod.norm_def,max_lt_iff,mem_ball_zero_iff,Real.norm_eq_abs]
  have inclP:P⊆U:=fun p h=>(split p).mpr ⟨abs_lt.mpr ⟨by linarith [h.1.1],h.1.2⟩,h.2⟩
  have inclN:N⊆U:=fun p h=>(split p).mpr ⟨abs_lt.mpr ⟨h.1.1,by linarith [h.1.2]⟩,h.2⟩
  have gp (p:ℝ × ℂ) (h:p∈U) (hp:0<p.1):p∈P:=⟨⟨hp,(abs_lt.mp ((split p).mp h).1).2⟩,((split p).mp h).2⟩
  have gn (p:ℝ × ℂ) (h:p∈U) (hn:p.1<0):p∈N:=⟨⟨(abs_lt.mp ((split p).mp h).1).1,hn⟩,((split p).mp h).2⟩
  obtain ⟨a,as,ap⟩:=one_strict_sign_on_connected_set (U:=P) (isPreconnected_Ioo.prod isPreconnected_ball)
    (fun p h=>(inside (inclP h)).1.continuousWithinAt) (fun p h eq=>h.1.1.ne' ((inside (inclP h)).2.mp eq))
  obtain ⟨b,bs,bn⟩:=one_strict_sign_on_connected_set (U:=N) (isPreconnected_Ioo.prod isPreconnected_ball)
    (fun p h=>(inside (inclN h)).1.continuousWithinAt) (fun p h eq=>h.1.2.ne ((inside (inclN h)).2.mp eq))
  have signDiff:a≠b:=by
    rintro rfl
    have uh:U∈𝓝 (0:ℝ × ℂ):=ball_mem_nhds (0:ℝ × ℂ) rp
    obtain ⟨p,sign,dom⟩:∃p:ℝ × ℂ,a*g p<0 ∧ p∈U:=by
      rcases as with rfl|rfl
      · obtain ⟨t,lt,dom⟩:=(neg.and_eventually uh).exists
        exact ⟨t,by simpa using lt,dom⟩
      · obtain ⟨t,gt,dom⟩:=(pos.and_eventually uh).exists
        exact ⟨t,by simpa using gt,dom⟩
    rcases lt_trichotomy p.1 0 with lt|eq|gt
    · exact (bn p (gn p dom lt)).not_gt sign
    · rw [(inside dom).2.mpr eq,mul_zero] at sign
      exact (lt_irrefl _ sign)
    · exact (ap p (gp p dom gt)).not_gt sign
  have opposite:b= -a:=by rcases as with rfl|rfl <;> rcases bs with rfl|rfl <;> norm_num at *
  refine ⟨a,as,Filter.eventually_of_mem (ball_mem_nhds (0:ℝ × ℂ) rp) ?_⟩
  intro p dom pn
  rcases pn.lt_or_gt with lt|gt
  · have sign:=bn p (gn p dom lt)
    rw [opposite,neg_mul,neg_pos] at sign
    nlinarith only [mul_pos_of_neg_of_neg lt sign]
  · have sign:=ap p (gp p dom gt)
    nlinarith only [mul_pos gt sign]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_sides_of_hyperplane_zero_germ
