import TwoAxisHelicoid.PaperActualOppositeFiniteConjugateEndpointPairs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
/-- The actual coordinate interval of an axial section has either two
infinite ends or two finite ends at equal distance from its axis value. -/
theorem open_convex_conjugate_range_with_axial_reflection
    {F:Type*}[TopologicalSpace F](e:F≃ₜF)(v:F→ℝ)(a:ℝ)(anchor:a∈range v)
    (embedding:IsOpenEmbedding v)(convex:Convex ℝ (range v))(reflect:∀q,v (e q)+v q=2*a):
    range v=univ ∨ ∃d>0,range v=Ioo (a-d) (a+d):=by
  let U:=range v
  have openU:IsOpen U:=embedding.isOpen_range
  have rev(x:ℝ)(hx:x∈U):2*a-x∈U:=by
    obtain ⟨q,rfl⟩:=hx
    exact ⟨e q,by linarith [reflect q]⟩
  have between(x y:ℝ)(hy:y∈U)(above:max x (2*a-x)<y):x∈U:=by
    have l:= (le_max_left x (2*a-x)).trans_lt above
    have r:= (le_max_right x (2*a-x)).trans_lt above
    exact convex.ordConnected.out (rev y hy) hy ⟨by linarith,l.le⟩
  by_cases bounded:BddAbove U
  · right
    let b:=sSup U
    have strict(y:ℝ)(hy:y∈U):y<b:=by
      obtain ⟨δ,dp,ball⟩:=Metric.isOpen_iff.mp openU y hy
      have ext:y+δ/2∈U:=ball (by rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos dp)];exact half_lt_self dp)
      exact (lt_add_of_pos_right y (half_pos dp)).trans_le (le_csSup bounded ext)
    refine ⟨b-a,sub_pos.mpr (strict a anchor),?_⟩
    ext x
    constructor
    · intro hx
      have l:=strict (2*a-x) (rev x hx)
      have r:=strict x hx
      exact ⟨by linarith,by linarith⟩
    · intro hx
      have h₁:a-(b-a)<x:=hx.1
      have h₂:x<a+(b-a):=hx.2
      have z:max x (2*a-x)<b:=max_lt (by linarith) (by linarith)
      obtain ⟨y,hy,more⟩:=(lt_isLUB_iff (isLUB_csSup ⟨a,anchor⟩ bounded)).mp z
      exact between x y hy more
  · left
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,hy,upper⟩:=not_bddAbove_iff.mp bounded (max x (2*a-x))
    exact between x y hy upper
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_convex_conjugate_range_with_axial_reflection
