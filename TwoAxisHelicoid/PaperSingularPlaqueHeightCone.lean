import TwoAxisHelicoid.PaperSeparatedRawSingularPlaques
import TwoAxisHelicoid.PaperCoincidentPlaqueZeroSets
import TwoAxisHelicoid.PaperCountableStrictSupportPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology ContDiff

theorem physicalPlaquePoint_vertical_decomposition (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))
    (v:ℂ→ℝ) (o:E3) (t:ℝ) (z:ℂ) :
    physicalPlaquePoint T v o (t,z)=coordinateToEuclidean (physicalPlaqueGraph T v o z)+
      t • coordinateToEuclidean (T ![0,0,1]) := by
  have eq:graphCartesianPoint v (t,z)=euclideanGraph v z+t • ![0,0,1]:=by
    funext j
    fin_cases j <;> simp [graphCartesianPoint,euclideanGraph]
  rw [physicalPlaquePoint,eq,physicalPlaqueGraph,map_add,map_add,map_add,map_smul,map_smul]
  abel

/-- The forbidden balls along a genuine centered singular disk give a
linear lower bound for absolute signed height on the full singular set
near its center, measured against the actual Euclidean distance. -/
theorem RawSingularCenteredGraph.singular_height_controls_distance
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {A:BlowdownRegularAtlas s a l S L}
    {o:E3} {r α:ℝ} (P:RawSingularCenteredGraph A o r) (rp:0<r) (ap:0<α)
    (voids:∀ z∈ball (0:ℂ) r \ {0},Disjoint (ball (coordinateToEuclidean (P.position z)) (α*‖z‖)) S) :
    ∃ C:ℝ,0<C ∧ ∀ᶠ y in 𝓝 o,y∈S → dist y o≤C*|P.heightGap y| := by
  obtain ⟨J,jp,space⟩:=physical_orthogonal_plaque_spatial_bound (A:=A)
  let V:=coordinateToEuclidean (P.frame ![0,0,1])
  let C:=1+‖V‖*(1+J/α)
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  have nh:Tendsto P.basePoint (𝓝 o) (𝓝 0):=P.basePoint_center ▸ P.basePoint_continuous.continuousAt.tendsto
  filter_upwards [nh.eventually (ball_mem_nhds _ rp)] with y hz
  intro ys
  let z:=P.basePoint y
  let g:=P.heightGap y
  let q:=coordinateToEuclidean (P.position z)
  have eq:y=q+g • V:= (physicalPlaquePoint_inverse P.frame P.height o y).symm.trans
    (physicalPlaquePoint_vertical_decomposition P.frame P.height o g z)
  have distance:dist y q=|g| *‖V‖:=by rw [dist_eq_norm,eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have lower:α*‖z‖≤dist y q:=by
    by_cases zero:z=0
    · simpa only [zero,norm_zero,mul_zero] using dist_nonneg (x:=y) (y:=q)
    · exact le_of_not_gt (fun near=>Set.disjoint_left.mp (voids z ⟨hz,zero⟩) (show y∈ball q (α*‖z‖) from near) ys)
  have inner:‖z‖≤(|g| *‖V‖)/α:=(le_div_iff₀ ap).mpr (by linarith only [distance,lower])
  calc
    dist y o ≤ dist y q+dist q o:=dist_triangle _ _ _
    _ ≤ |g| *‖V‖+J*‖z‖:=by rw [distance];exact add_le_add (le_refl _) (space o r P z hz)
    _ ≤ |g| *‖V‖+J*(|g| *‖V‖/α):=by gcongr
    _ = (‖V‖*(1+J/α))*|g|:=by ring
    _ ≤ C*|g|:=mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (abs_nonneg _)

/-- A differentiable one-sided height with a linear cone estimate on a
spatial set supplies a strict supporting linear functional for that set. -/
theorem localStrictSupportPoints_of_differentiable_height {S:Set E3} {o:E3} (so:o∈S) (f:E3→ℝ)
    (zero:f o=0) (diff:DifferentiableAt ℝ f o) {C:ℝ} (cp:0<C)
    (bound:∀ᶠ y in 𝓝 o,y∈S → dist y o≤C*f y) : o∈localStrictSupportPoints S:=by
  let B:=fderiv ℝ f o
  let c:=1/(2*C)
  have pc:0<c:=by dsimp [c];positivity
  refine ⟨so,B,c,pc,?_⟩
  have rem:∀ᶠ y in 𝓝 o,|f y-B (y-o)|≤c*‖y-o‖:=by
    simpa only [B,zero,sub_zero,Real.norm_eq_abs] using diff.hasFDerivAt.isLittleO.bound pc
  have eq:2*c=1/C:=by dsimp [c];field_simp
  filter_upwards [bound,rem] with y h err
  intro ys
  have lo:2*c*‖y-o‖≤f y:=by
    rw [eq,one_div,inv_mul_eq_div]
    apply (div_le_iff₀ cp).mpr
    simpa only [dist_eq_norm,mul_comm] using h ys
  linarith only [lo,(abs_le.mp err).2]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.singular_height_controls_distance
#print axioms TwoAxisHelicoid.Paper.localStrictSupportPoints_of_differentiable_height
