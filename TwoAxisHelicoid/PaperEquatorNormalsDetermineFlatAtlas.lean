import TwoAxisHelicoid.PaperFlatPlaneFromEquatorTangencies
import TwoAxisHelicoid.PaperEquatorOriginalNormalWitness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Two sign-independent vectors approached by the same vectors to
arbitrary precision agree up to sign. -/
theorem unoriented_vectors_eq_of_common_approximations {E:Type*} [NormedAddCommGroup E]
    {m n:E}(approx:∀ε:ℝ,0<ε→∃p:E,(dist p m<ε ∨ dist p (-m)<ε) ∧ (dist p n<ε ∨ dist p (-n)<ε)):
    m=n ∨ m= -n:=by
  by_contra! bad
  let δ:=min (dist m n) (dist m (-n))
  have pd:0<δ:=lt_min (dist_pos.mpr bad.1) (dist_pos.mpr bad.2)
  obtain ⟨p,h₁,h₂⟩:=approx (δ/2) (half_pos pd)
  have both {a b:E}(am:dist p a<δ/2)(bn:dist p b<δ/2):dist a b<δ:=by
    have tr:=dist_triangle a p b
    rw [dist_comm a p] at tr
    linarith
  have d₁:δ≤dist m n:=min_le_left _ _
  have d₂:δ≤dist m (-n):=min_le_right _ _
  rcases h₁ with h|h <;> rcases h₂ with b|b
  · exact (both h b).not_ge d₁
  · exact (both h b).not_ge d₂
  · have e:dist (-m) n=dist m (-n):=by simpa only [neg_neg] using (dist_neg_neg m (-n))
    exact (e ▸ both h b).not_ge d₂
  · exact ((dist_neg_neg m n) ▸ both h b).not_ge d₁

/-- Positional and unoriented-normal witnesses everywhere on a plane
force the entire plane to be a union of flat regular leaves in the
new atlas. The local raw original normals and the harmonic
critical-fiber theorem supply the geometric compatibility. -/
theorem BlowdownRegularAtlas.flat_plane_of_original_normal_approximations
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (finer:(l:Filter ℕ)≤atTop)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3)(unit:∀q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}{c:ℝ}(mn:‖m‖=1)(nonempty:∃y:E3,y∉S ∧ inner ℝ y m=c)
    (witness:∀x:E3,inner ℝ x m=c→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ j in (l:Filter ℕ),
      ∃p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) x<ρ ∧ (‖N p-m‖<ε ∨ ‖N p+m‖<ε)):
    IsFlatBlowdownPlane A m c:=by
  have inside(x:E3)(eq:inner ℝ x m=c):x∈L:=by
    by_contra miss
    obtain ⟨V,near,away⟩:=outside x miss
    obtain ⟨ρ,rp,sub⟩:=Metric.mem_nhds_iff.mp near
    obtain ⟨j,loc,forbid⟩:=((witness x eq ρ 1 rp zero_lt_one).and (finer away)).exists
    obtain ⟨p,hp,_⟩:=loc
    exact forbid p (sub (mem_ball.mpr hp))
  obtain ⟨y,yr,yp⟩:=nonempty
  apply A.flat_plane_of_equator_tangencies mn (fun _ hx=>inside _ hx) ⟨y,⟨inside _ yp,yr⟩,yp⟩
  intro x hx eq
  let Q:=A.patches x hx
  let n:=euclideanUnitChartNormal Q.position 0
  have sign:m=n ∨ m= -n:=by
    apply unoriented_vectors_eq_of_common_approximations
    intro ε ep
    obtain ⟨r,rp,near⟩:=raw_uniform_nearby_unoriented_normals finer A hx regular hits outside N unit orth ep
    obtain ⟨j,there,local₀⟩:=((witness x eq r ε rp ep).and near).exists
    obtain ⟨p,hp,h₁⟩:=there
    exact ⟨N p,by simpa only [dist_eq_norm,sub_neg_eq_add] using h₁,
      by simpa only [dist_eq_norm,sub_neg_eq_add] using local₀ p hp⟩
  let z0:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  intro v hv
  rw [←A.tangentPlane_eq_of_patch hx Q z0 Q.center] at hv
  obtain ⟨w,rfl⟩:=hv
  have dn:inner ℝ (coordinateToEuclidean (fderiv ℝ Q.position 0 w)) n=0:=
    (chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular 0 z0) _).mp ⟨w,rfl⟩
  rcases sign with h|h
  · rwa [h]
  · rw [h,inner_neg_right,neg_eq_zero];exact dn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unoriented_vectors_eq_of_common_approximations
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.flat_plane_of_original_normal_approximations
