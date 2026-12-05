import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal

theorem material_segment_on_a_true_axis_has_its_exact_ambient_chord_length
    {M:Type*}[TopologicalSpace M](X:M→E3)(emb:IsEmbedding X)(m:E3)(unit:‖m‖=1)
    (line:∀t:ℝ,∃p:M,X p=t • m)(p q:M){t u:ℝ}(ps:X p=t • m)(qs:X q=u • m):
    HasShortPhysicalPath X p q (dist (X p) (X q)):=by
  choose F eq using line
  have cont:Continuous F:=emb.isInducing.continuous_iff.mpr (by
    have id:X ∘ F=(fun t:ℝ=>t • m):=funext eq
    rw [id];exact continuous_id.smul continuous_const)
  have start:F t=p:=emb.injective ((eq t).trans ps.symm)
  have finish:F u=q:=emb.injective ((eq u).trans qs.symm)
  let γ:Path p q:=((Path.segment t u).map cont).cast start.symm finish.symm
  have d(x y:ℝ):dist (x • m) (y • m)=dist x y:=by rw [dist_eq_norm,←sub_smul,norm_smul,unit,mul_one,dist_eq_norm]
  refine ⟨γ,nndist t u,?_,LipschitzWith.of_dist_le_mul ?_⟩
  · rw [ps,qs,d];rfl
  · intro j k
    change dist (X (F (AffineMap.lineMap t u (j:ℝ)))) (X (F (AffineMap.lineMap t u (k:ℝ))))≤_
    rw [eq,eq,d]
    exact (lipschitzWith_lineMap (𝕜:=ℝ) t u).dist_le_mul j k

private theorem coordinate_scalar_x (t:ℝ):coordinateToEuclidean ![t,0,0]=t • e1:=by
  apply PiLp.ext;intro j;fin_cases j <;> simp [e1]
private theorem coordinate_scalar_z (t:ℝ):coordinateToEuclidean ![0,0,t]=t • e3:=by
  apply PiLp.ext;intro j;fin_cases j <;> simp [e3]

theorem all_scaled_genuine_axes_contain_their_entire_physical_lines
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3){a:ℝ}(ap:0<a)(t:ℝ):
    ∃p:s.carrier,a • coordinateToEuclidean (s.position p)=t • m:=by
  rcases axis with rfl|rfl
  · obtain ⟨p,h⟩:=horizontal (t/a)
    exact ⟨p,by rw [h,coordinate_scalar_x,smul_smul,mul_div_cancel₀ _ ap.ne']⟩
  · obtain ⟨p,h⟩:=vertical (t/a)
    exact ⟨p,by rw [h,coordinate_scalar_z,smul_smul,mul_div_cancel₀ _ ap.ne']⟩

theorem original_material_on_either_axis_is_on_the_named_axis_or_at_zero_height
    (s:PaperSurface){m:E3}(axis:m=e1 ∨ m=e3)(a:ℝ)(p:s.carrier)(hit:p∉s.axisComplement):
    let x:=a • coordinateToEuclidean (s.position p)
    (∃t:ℝ,x=t • m) ∨ inner ℝ x m=0:=by
  intro x
  have ext:(s.position p 1=0 ∧ s.position p 2=0) ∨ (s.position p 0=0 ∧ s.position p 1=0):=by
    by_contra! fail
    exact hit ⟨fun h=>fail.1 h.1 h.2,fun h=>fail.2 h.1 h.2⟩
  have one (h:s.position p 1=0 ∧ s.position p 2=0):x=(a*s.position p 0) • e1:=by
    have eq:s.position p=![s.position p 0,0,0]:=by ext i;fin_cases i <;> simp [h.1,h.2]
    change a • coordinateToEuclidean (s.position p)=_
    rw [eq,coordinate_scalar_x,smul_smul];rfl
  have three (h:s.position p 0=0 ∧ s.position p 1=0):x=(a*s.position p 2) • e3:=by
    have eq:s.position p=![0,0,s.position p 2]:=by ext i;fin_cases i <;> simp [h.1,h.2]
    change a • coordinateToEuclidean (s.position p)=_
    rw [eq,coordinate_scalar_z,smul_smul];rfl
  have orth:inner ℝ e1 e3=0:=by simp [inner_e3,e1]
  rcases axis with rfl|rfl <;> rcases ext with h|h
  · exact Or.inl ⟨_,one h⟩
  · right;rw [three h,real_inner_smul_left,real_inner_comm,orth,mul_zero]
  · right;rw [one h,real_inner_smul_left,orth,mul_zero]
  · exact Or.inl ⟨_,three h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_segment_on_a_true_axis_has_its_exact_ambient_chord_length
#print axioms TwoAxisHelicoid.Paper.original_material_on_either_axis_is_on_the_named_axis_or_at_zero_height

