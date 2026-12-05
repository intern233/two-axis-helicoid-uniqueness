import TwoAxisHelicoid.PaperAtANonzeroIsolatedAxialLevelEveryTrueSampleHasAShortPathToAnActualAxis
import TwoAxisHelicoid.PaperCompleteOriginalAxesHaveExactChordPathsAndTheOtherAxisStaysFar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- At a nonzero isolated singular point of a flat level on a genuine
axis, every original sample sufficiently close in ambient position is
within any prescribed material length of the exact scaled axis point.
The modulus is common to all samples on a member of the original
ultrafilter. No independent chord-arc or end theorem is assumed. -/
theorem every_sample_at_a_flat_axial_singularity_is_shortly_joined_to_the_exact_physical_axis_point
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(axis:m=e1 ∨ m=e3)(t:ℝ)(tn:t≠0)
    (sing:∀V∈𝓝 (t • m),∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (flat:IsFlatBlowdownPlane A m t)(unique:∀x∈S,inner ℝ x m=t → x=t • m):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball (t • m) h →
      ∃w:s.carrier,X i w=t • m ∧ HasShortPhysicalPath (X i) p w ε:=by
  intro X ε ep
  let z:=t • m
  have unit:‖m‖=1:=flat.1
  have nonempty:t • m≠0:=by intro zero;have h:=congrArg norm zero;rw [norm_smul,unit,mul_one,norm_zero,Real.norm_eq_abs,abs_eq_zero] at h;exact tn h
  have fixed:trueMaterialAxisHalfTurn m z=z:=by dsimp [z];rw [map_smul,(true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis).1]
  have level:inner ℝ z m=t:=by dsimp [z];rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  let e:=min (ε/8) (|t|/8)
  have tp:0 < |t|:=abs_pos.mpr tn
  have pos:0<e:=lt_min (by positivity) (by positivity)
  have ee:e≤ε/8:=min_le_left _ _
  have et:e≤|t|/8:=min_le_right _ _
  obtain ⟨h,hp,event⟩:=every_sample_at_a_flat_isolated_axial_singular_level_is_shortly_joined_to_a_true_axis
    s normal horizontal vertical finer shr A regular hits outside axis nonempty fixed sing level flat unique e pos
  refine ⟨min h e,lt_min hp pos,?_⟩
  filter_upwards [event] with i all
  intro p pn
  obtain ⟨w,off,path⟩:=all p (ball_subset_ball (min_le_left _ _) pn)
  have near:dist (X i w) z<2*e:=by
    have pd:dist (X i p) z<e:=(mem_ball.mp pn).trans_le (min_le_right _ _)
    linarith [path.dist_le,dist_triangle (X i w) (X i p) z]
  have onAxis:∃v:ℝ,X i w=v • m:=by
    rcases original_material_on_either_axis_is_on_the_named_axis_or_at_zero_height s axis (a i) w off with good|bad
    · exact good
    · have bound:=abs_real_inner_le_norm (X i w-z) m
      rw [inner_sub_left,show inner ℝ (X i w) m=0 from bad,level,zero_sub,abs_neg,unit,mul_one,←dist_eq_norm] at bound
      exfalso;linarith
  obtain ⟨v,wv⟩:=onAxis
  have line(u:ℝ):∃y:s.carrier,X i y=u • m:=all_scaled_genuine_axes_contain_their_entire_physical_lines s horizontal vertical axis (A.positive i) u
  obtain ⟨y,eq⟩:=line t
  have emb:IsEmbedding (X i):=(Homeomorph.smulOfNeZero (a i) (A.positive i).ne').isEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  have segment:=material_segment_on_a_true_axis_has_its_exact_ambient_chord_length (X i) emb m unit line w y wv eq
  have len:dist (X i w) (X i y)≤2*e:=eq ▸ near.le
  refine ⟨y,eq,?_⟩
  exact ((path.mono (by linarith):HasShortPhysicalPath (X i) p w (2*e)).trans_double (segment.mono len)).mono (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sample_at_a_flat_axial_singularity_is_shortly_joined_to_the_exact_physical_axis_point

