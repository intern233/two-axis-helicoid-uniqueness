import TwoAxisHelicoid.PaperAnySinglePlanarLimitLeafContainsItsWholeEquatorialCircleWhenThatCircleHasNoSingularPoint
import TwoAxisHelicoid.PaperRegularAtlasGivenNormalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A singular point or a genuine double sheet occurs on every
prescribed positive sphere of the same unmarked blowdown. Otherwise
two different whole equatorial circles would occupy planar regular leaves
with incompatible tangent planes at a common point of the sphere. -/
theorem every_positive_sphere_in_every_actual_blowdown_of_an_arbitrary_original_surface_has_a_singular_or_genuine_double_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (ρ:ℝ)(rp:0<ρ):∃x:E3,‖x‖=ρ ∧ (x∈S ∨ HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L x):=by
  classical
  by_cases singular:∃z∈S,‖z‖=ρ
  · obtain ⟨z,sz,rad⟩:=singular
    exact ⟨z,rad,Or.inl sz⟩
  by_contra miss
  have noDouble(z:E3)(rad:‖z‖=ρ):¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l S L z:=
    fun dbl=>miss ⟨z,rad,Or.inr dbl⟩
  obtain ⟨i,j,ij,detect⟩:=two_different_fixed_coordinate_equators_have_singular_double_or_entire_planar_leaf_contacts_on_every_sphere_of_every_blowdown s normal
  obtain ⟨h,hi,hj⟩:∃h:Fin 3,h≠i ∧ h≠j:=by fin_cases i <;> fin_cases j <;> decide
  let m(k:Fin 3):E3:=EuclideanSpace.single k 1
  have mu(k:Fin 3):‖m k‖=1:=by simp [m]
  have coord(k:Fin 3)(v:E3):inner ℝ v (m k)=v k:=by
    rw [real_inner_comm,show m k=EuclideanSpace.single k 1 from rfl,EuclideanSpace.inner_single_left,map_one,one_mul]
  let y:=ρ • m h
  have yn:‖y‖=ρ:=by rw [show y=ρ • m h from rfl,norm_smul,Real.norm_of_nonneg rp.le,mu,mul_one]
  have atY(k:Fin 3)(sel:k=i ∨ k=j)(hk:h≠k):
      y∈L\S ∧ ∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) (m k)=0:=by
    obtain ⟨x,nx,_,xl,contact⟩:=detect k sel A finer sh regular hits outside ρ rp
    have ns:x∉S:=fun sx=>singular ⟨x,sx,nx⟩
    have flat:∀z∈A.leaf x,z k=0:=(contact.resolve_left ns).resolve_left (noDouble x nx)
    have all:=a_planar_leaf_meeting_a_regular_great_circle_contains_the_whole_circle s finer A regular hits outside ⟨xl,ns⟩ (mu k) nx
      (fun z hz=>(coord k z).trans (flat z hz)) (fun z rz _ sz=>singular ⟨z,sz,rz⟩)
    have yz:inner ℝ y (m k)=0:=by rw [coord];simp [y,m,hk.symm]
    have member:=all (show ‖y‖=ρ ∧ inner ℝ y (m k)=0 from ⟨yn,yz⟩)
    let H:E3→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin 3=>ℝ) k
    have tangent:=A.leaf_tangent_of_constant_height ⟨xl,ns⟩ H (d:=0) flat
    exact ⟨A.leaf_subset_regular ⟨xl,ns⟩ member,fun v hv=>(coord k _).trans (tangent y member v hv)⟩
  obtain ⟨yr,oi⟩:=atY i (Or.inl rfl) hi
  have oj:=(atY j (Or.inr rfl) hj).2
  let v:=WithLp.ofLp (m j)
  have right:coordinateToEuclidean v=m j:=rfl
  have inT:v∈A.tangentPlane y:=(regular_atlas_tangent_iff_orthogonal_to_given_normal A yr (mu i) oi v).mpr (by rw [right,coord];simp [m,ij])
  have wrong:=oj v inT
  rw [right,real_inner_self_eq_norm_sq,mu,one_pow] at wrong
  exact one_ne_zero wrong
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_sphere_in_every_actual_blowdown_of_an_arbitrary_original_surface_has_a_singular_or_genuine_double_point

