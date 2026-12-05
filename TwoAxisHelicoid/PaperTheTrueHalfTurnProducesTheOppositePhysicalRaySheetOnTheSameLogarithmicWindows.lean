import TwoAxisHelicoid.PaperAllRealHalfTurnsInTheCompatibleOriginalMaterialSheetHaveTheSameHeightChirality
import TwoAxisHelicoid.TwoAxisHalfTurnNormalRigidity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- The genuine material Schwarz half turn around the concentration
axis on the original embedding, with the action on both the spatial
position and its actual transverse normal coordinate. -/
theorem the_true_axial_half_turn_reflects_spatial_position_and_reverses_axial_normal
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3):
    let X:=coordinateToEuclidean ∘ s.position
    ∃f:s.carrier≃ₜs.carrier,∀q,X (f q)=(2*inner ℝ m (X q)) • m-X q ∧ inner ℝ m (N (f q))= -inner ℝ m (N q):=by
  intro X
  obtain ⟨f,g,fx,gz,_,_,fn,gn⟩:=paper_two_axis_halfTurn_normal_anti s horizontal vertical nc unit orth
  rcases axis with rfl|rfl
  · have h(v:E3):inner ℝ e1 v=v 0:=by simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
    refine ⟨f,fun q=>⟨?_,by rw [h,h];exact fn q⟩⟩
    change coordinateToEuclidean (s.position (f q))=_
    rw [fx,h]
    apply PiLp.ext;intro k;fin_cases k <;> simp [X,e1,halfTurnX];ring
  · have h(v:E3):inner ℝ e3 v=v 2:=by simp [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three]
    refine ⟨g,fun q=>⟨?_,by rw [h,h];exact gn q⟩⟩
    change coordinateToEuclidean (s.position (g q))=_
    rw [gz,h]
    apply PiLp.ext;intro k;fin_cases k <;> simp [X,e3,halfTurnZ];ring

/-- Applying the real spatial symmetry to every point gives the
opposite straight-ray sheet, at the same logarithmic threshold and
with exactly the same actual heights. -/
def TrueCenteredAxialLogarithmicWindow.oppositeRay
    {s:PaperSurface}{N:s.carrier→E3}{m u:E3}{P:E3→L[ℝ]ℂ}{A:ℝ}
    (w:TrueCenteredAxialLogarithmicWindow s N m u P A)(f:s.carrier≃ₜs.carrier)
    (mu:‖m‖=1)(hu:inner ℝ m u=0)(pm:P m=0)
    (ax:∀q,coordinateToEuclidean (s.position (f q))=(2*inner ℝ m (coordinateToEuclidean (s.position q))) • m-coordinateToEuclidean (s.position q) ∧ inner ℝ m (N (f q))= -inner ℝ m (N q)):
    TrueCenteredAxialLogarithmicWindow s N m (-u) (-P) A:=by
  let X:=coordinateToEuclidean ∘ s.position
  have h(q):inner ℝ m (X (f q))=inner ℝ m (X q):=by
    change inner ℝ m (coordinateToEuclidean (s.position (f q)))=_
    rw [(ax q).1,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,mu,one_pow,mul_one]
    change 2*inner ℝ m (X q)-inner ℝ m (X q)=inner ℝ m (X q)
    ring
  refine ⟨w.threshold,⟨f ∘ w.graph,f.continuous.comp w.graph.continuous⟩,f.injective.comp w.injective,?_,?_,?_,?_,?_⟩
  · intro z
    change -P (coordinateToEuclidean (s.position (f (w.graph z))))=_
    rw [(ax _).1,map_sub,map_smul,pm,smul_zero,zero_sub,neg_neg,w.projection]
  · intro z iz
    change coordinateToEuclidean (s.position (f (w.graph z)))=_
    rw [(ax _).1,w.seed z iz,real_inner_smul_right,hu,mul_zero,mul_zero,zero_smul,zero_sub,smul_neg]
  · intro z
    change inner ℝ m (N (f _))≠0
    rw [(ax _).2]
    exact neg_ne_zero.mpr (w.transverse z)
  · intro ε ep
    obtain ⟨R,bd⟩:=w.sublinear ε ep
    refine ⟨R,?_⟩
    intro z zr
    change |inner ℝ m (X (f (w.graph z)))|≤_
    rw [h]
    exact bd _ zr
  · intro z nz iz
    change inner ℝ m (X (f (w.graph z)))≠0
    rw [h]
    exact w.halfTurn z nz iz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_axial_half_turn_reflects_spatial_position_and_reverses_axial_normal
#print axioms TwoAxisHelicoid.Paper.TrueCenteredAxialLogarithmicWindow.oppositeRay

