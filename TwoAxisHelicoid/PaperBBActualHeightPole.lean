import TwoAxisHelicoid.PaperPhysicalLogHalfplane
import TwoAxisHelicoid.PaperBBHeightProperness

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- BB §4.3 in the actual Gauss logarithm: the inverse charts are those
of F−kappa and −F−kappa. Their closed images and their disjointness are derived
from the inverse laws and kappa>0. All remaining height hypotheses speak
only about ordinary horizontal level sets on the physical annulus. -/
theorem bb_height_double_pole_of_actual_log_halfplanes {r ρ R kappa H : ℝ}
    (hr : 0≤r) (lt : r<ρ) (small : ρ<R) (pos : 0<kappa)
    {W : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (inj : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    {F : BBClosedRoundTail r ρ→ℂ} (cf : Continuous F)
    (plus : BBNormLogInverse (BBClosedRoundTail r ρ) (fun z=>W z.val) (fun z=>F z-(kappa:ℂ)))
    (minus : BBNormLogInverse (BBClosedRoundTail r ρ) (fun z=>W z.val) (fun z=> -F z-(kappa:ℂ)))
    (tail : ∀ c : ℝ,∃ K : Set (BBClosedRoundTail r ρ),IsCompact K ∧
      ∀ x : BBClosedRoundTail r ρ,(W x.val).re=c → x∉K → kappa < |(F x).re|)
    (crossing : ∀ c : ℝ, H < |c| → ∃ A : Set (BBClosedRoundTail r ρ),IsPreconnected A ∧
      (∀ x∈A,(W x.val).re=c) ∧ (∃ p∈A,kappa<(F p).re) ∧ (∃ q∈A,(F q).re< -kappa))
    (limbs : ∀ c : ℝ,Nonempty (BBHorizontalLevelArms (BBClosedRoundTail r ρ) (fun z=>W z.val) c)) :
    r=0 ∧ MeromorphicAt W 0 ∧ meromorphicOrderAt W 0=((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv W) 0 ∧ meromorphicOrderAt (deriv W) 0=((-2:ℤ):WithTop ℤ) := by
  have cw : Continuous (fun z : BBClosedRoundTail r ρ => W z.val) :=
    continuous_iff_continuousAt.mpr (fun x=>(an x.val ⟨x.property.1,x.property.2.trans_lt small⟩).continuousAt.comp
      continuous_subtype_val.continuousAt)
  let P := plus.patch cw (cf.sub continuous_const)
  let Q := minus.patch cw (cf.neg.sub continuous_const)
  have pval (x : BBClosedRoundTail r ρ) : P.separator x=(F x).re-kappa := by rfl
  have qval (x : BBClosedRoundTail r ρ) : Q.separator x= -(F x).re-kappa := by rfl
  refine bb_round_height_poles_of_gauss_geometry (H:=H) hr lt small an inj P Q ?_ ?_ ?_ limbs
  · rw [P.closed_image,Q.closed_image]
    apply Set.disjoint_left.mpr
    intro x hx hy
    change 0≤P.separator x at hx
    change 0≤Q.separator x at hy
    rw [pval] at hx
    rw [qval] at hy
    linarith
  · intro c
    obtain ⟨K,ck,ends⟩ := tail c
    refine ⟨K,ck,?_⟩
    intro x eq hx
    rw [pval,qval]
    rcases lt_abs.mp (ends x eq hx) with a|a
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro c far
    obtain ⟨A,co,level,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := crossing c far
    exact ⟨A,co,level,⟨p,hp,by rw [pval]; linarith⟩,⟨q,hq,by rw [qval]; linarith⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bb_height_double_pole_of_actual_log_halfplanes
