import TwoAxisHelicoid.PaperTheTrueMaterialLogSheetHasOneHeightChiralityAcrossBothSidesOfItsStraightAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- A single choice of increasing or decreasing height applies to the
positive angular half turn on all finite-width windows, at all sufficiently
large radii for each window. This also compares the two directions
which leave the true physical ray. -/
theorem one_chirality_controls_every_half_turn_on_all_compatible_two_sided_original_logarithmic_windows
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m u:E3}(mu:‖m‖=1)(P:E3→L[ℝ]ℂ)(iso:∀v,‖fixedNormalProjection m v‖=‖P v‖)
    (ker:∀v:E3,P v=0 ↔ v∈range (fun t:ℝ=>t • m))(hu:inner ℝ m u=0)(f:s.carrier≃ₜs.carrier)
    (ax:∀q,P (coordinateToEuclidean (s.position (f q)))= -P (coordinateToEuclidean (s.position q)) ∧
      inner ℝ m (coordinateToEuclidean (s.position (f q)))=inner ℝ m (coordinateToEuclidean (s.position q)))
    (W:(A:{a:ℝ//0<a})→TrueCenteredAxialLogarithmicWindow s N m u P A)
    (agree:∀A B,∀z:ℂ,∀ha:(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ),∀hb:(W B).threshold≤z.re ∧ |z.im|≤(B:ℝ),(W A).graph ⟨z,ha⟩=(W B).graph ⟨z,hb⟩):
    let D:=fun A:{a:ℝ//0<a}=>{z:ℂ|(W A).threshold≤z.re ∧ |z.im|≤(A:ℝ)}
    let H:=fun A (z:D A)=>inner ℝ m (coordinateToEuclidean (s.position ((W A).graph z)))
    (∀A:{a:ℝ//0<a},Real.pi≤(A:ℝ)→∀z v:D A,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H A z<H A v) ∨
    (∀A:{a:ℝ//0<a},Real.pi≤(A:ℝ)→∀z v:D A,(v:ℂ)=(z:ℂ)+(Real.pi:ℂ)*Complex.I→H A v<H A z):=by
  intro D H
  let apo:{a:ℝ//0<a}:=⟨Real.pi,Real.pi_pos⟩
  have ord(A:{a:ℝ//0<a})(ha:Real.pi≤(A:ℝ)):=the_actual_centered_material_logarithmic_window_has_one_strict_axial_height_order s N nc unit orth mu P iso ker hu f ax ha (W A)
  have marks(A:{a:ℝ//0<a})(ha:Real.pi≤(A:ℝ)):∃(p q:D A)(v w:D apo),
      (q:ℂ)=(p:ℂ)+(Real.pi:ℂ)*Complex.I ∧ (w:ℂ)=(v:ℂ)+(Real.pi:ℂ)*Complex.I ∧ H A p=H apo v ∧ H A q=H apo w:=by
    let L:=max (W A).threshold (W apo).threshold
    let x:ℂ:=L
    let y:=x+(Real.pi:ℂ)*Complex.I
    have xr:x.re=L:=rfl
    have xi:x.im=0:=rfl
    have yr:y.re=L:=by simp [y,x,L]
    have yi:y.im=Real.pi:=by simp [y,x]
    have xp:x∈D A:=by change (W A).threshold≤x.re ∧ |x.im|≤_;rw [xr,xi,abs_zero];exact ⟨le_max_left _ _,A.2.le⟩
    have yp:y∈D A:=by change (W A).threshold≤y.re ∧ |y.im|≤_;rw [yr,yi,abs_of_pos Real.pi_pos];exact ⟨le_max_left _ _,ha⟩
    have xv:x∈D apo:=by change (W apo).threshold≤x.re ∧ |x.im|≤_;rw [xr,xi,abs_zero];exact ⟨le_max_right _ _,apo.2.le⟩
    have yv:y∈D apo:=by change (W apo).threshold≤y.re ∧ |y.im|≤_;rw [yr,yi,abs_of_pos Real.pi_pos];exact ⟨le_max_right _ _,le_rfl⟩
    exact ⟨⟨x,xp⟩,⟨y,yp⟩,⟨x,xv⟩,⟨y,yv⟩,rfl,rfl,congrArg (fun q=>inner ℝ m (coordinateToEuclidean (s.position q))) (agree A apo x xp xv),
      congrArg (fun q=>inner ℝ m (coordinateToEuclidean (s.position q))) (agree A apo y yp yv)⟩
  rcases ord apo le_rfl with inc|dec
  · left
    intro A ha
    rcases ord A ha with ok|bad
    · exact ok
    · obtain ⟨p,q,v,w,pq,vw,pv,qw⟩:=marks A ha
      have a:H apo v<H apo w:=inc v w vw
      have b:H A q<H A p:=bad p q pq
      rw [pv,qw] at b
      exact (a.not_gt b).elim
  · right
    intro A ha
    rcases ord A ha with bad|ok
    · obtain ⟨p,q,v,w,pq,vw,pv,qw⟩:=marks A ha
      have a:H apo w<H apo v:=dec v w vw
      have b:H A p<H A q:=bad p q pq
      rw [pv,qw] at b
      exact (a.not_gt b).elim
    · exact ok
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_chirality_controls_every_half_turn_on_all_compatible_two_sided_original_logarithmic_windows

