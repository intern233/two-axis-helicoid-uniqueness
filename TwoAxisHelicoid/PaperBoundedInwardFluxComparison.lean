import TwoAxisHelicoid.PaperInwardFluxComparison

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

/-- A uniform conjugate-height bound on each bounded polar cap gives a
bound on each full bounded spatial cylinder. Inward steps stay in a
fixed bounded cylinder up to the first polar cap. -/
theorem bounded_cylinder_flux_from_bounded_polar_caps {M:Type*}(U:Set M)(h p F:M→ℝ)
    {θ q a b D:ℝ}(tp:0<θ)(qp:0<q)(qa:q<a)(q1:q<1)(bp:0≤b)
    (pos:∀y∈U,0<h y)(pr:∀y∈U,0≤p y)
    (high:∀R:ℝ,∃C:ℝ,∀y∈U,p y≤R→h y≤R→θ*p y≤h y→|F y|≤C)
    (step:∀y∈U,h y<θ*p y→∃z∈U,p z=q*p y ∧ a*h y≤h z ∧ h z≤b*h y ∧ |F y-F z|≤D*p y):
    ∀R:ℝ,∃C:ℝ,∀y∈U,p y≤R→h y≤R→|F y|≤C:=by
  intro R
  let r:=max 1 R
  let t:=max r (b*(θ*r))
  let V:={y:M|y∈U ∧ p y≤r ∧ h y≤t}
  obtain ⟨B,cap⟩:=high t
  let G(y:M):ℝ:=max (|F y|-B) 0
  have nonneg(y:M):0≤G y:=le_max_right _ _
  have lip(y z:M):|G y-G z|≤|F y-F z|:=by
    have t:=abs_max_sub_max_le_abs (|F y|-B) (|F z|-B) 0
    rw [sub_sub_sub_cancel_right] at t
    exact t.trans (abs_abs_sub_abs_le_abs_sub _ _)
  have top(y:M)(hy:y∈V)(edge:θ*p y≤h y):|G y|≤0*(p y+h y):=by
    rw [abs_of_nonneg (nonneg y),zero_mul]
    refine max_le (sub_nonpos.mpr (cap y hy.1 (hy.2.1.trans (le_max_left _ _)) hy.2.2 edge)) le_rfl
  have next(y:M)(hy:y∈V)(low:h y<θ*p y):∃z∈V,p z=q*p y ∧ a*h y≤h z ∧ h z≤b*h y ∧ |G y-G z|≤D*p y:=by
    obtain ⟨z,hz,pz,lb,ub,ef⟩:=step y hy.1 low
    refine ⟨z,⟨hz,?_,?_⟩,pz,lb,ub,(lip y z).trans ef⟩
    · rw [pz];exact ((mul_le_mul_of_nonneg_right q1.le (pr y hy.1)).trans_eq (one_mul _)).trans hy.2.1
    · exact ub.trans ((mul_le_mul_of_nonneg_left (low.le.trans (mul_le_mul_of_nonneg_left hy.2.1 tp.le)) bp).trans (le_max_right _ _))
  obtain ⟨T,hT,all⟩:=inward_cone_flux_comparison V h p G tp qp qa q1 bp (le_rfl:0≤(0:ℝ))
    (fun y hy=>pos y hy.1) (fun y hy=>pr y hy.1) top next
  refine ⟨B+T*(r+t),?_⟩
  intro y hy py yy
  have v:y∈V:=⟨hy,py.trans (le_max_right _ _),yy.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have out:=all _ v
  rw [abs_of_nonneg (nonneg y)] at out
  have le:|F y|-B≤T*(r+t):=(le_max_left _ _).trans (out.trans (mul_le_mul_of_nonneg_left (add_le_add v.2.1 v.2.2) hT.le))
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_cylinder_flux_from_bounded_polar_caps
