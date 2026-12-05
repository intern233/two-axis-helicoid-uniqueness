import TwoAxisHelicoid.PaperAlignedMacroscopicMultigraphsAtAnyNonzeroFlatLevelControlTheReciprocalCurvatureOfAllMaterialInAnEquatorialConeFromTheActualCurvatureScaleToOneFixedMacroscopicRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A uniform physical cone estimate between moving inner and fixed outer radii passes
to the entire unbounded equatorial cone in the same curvature zoom. Curvature is tested
on arbitrary sequences of actual material approaching the specified pointed location. -/
theorem reciprocal_curvature_on_all_intermediate_physical_radii_controls_every_actual_seed_in_the_entire_pointed_equatorial_cone
    {M:Type*}{I:Type*}{l:Filter I}[NeBot l]
    (X:I→M→E3)(κ:I→M→ℝ)(q:I→M)(c:I→ℝ)(pos:∀i,0<c i)(blow:Tendsto c l atTop)
    (n:E3){γ D r:ℝ}(rp:0<r)
    (control:∀ᶠ i in l,∀v:M,D/c i≤dist (X i v) (X i (q i)) → dist (X i v) (X i (q i))<r →
      |inner ℝ (X i v-X i (q i)) n|≤γ*dist (X i v) (X i (q i)) →
      γ*dist (X i v) (X i (q i))*κ i v<1):
    let Z:=fun i (v:M)=>c i • (X i v-X i (q i))
    ∀x:E3,D<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀(v:I→M){k:ℝ},
      Tendsto (fun i=>Z i (v i)) l (𝓝 x) → (∀ᶠ i in l,k≤κ i (v i)/c i) → γ*‖x‖*k≤1:=by
  intro Z x beyond cone v k conv seed
  let d:=fun i=>dist (X i (v i)) (X i (q i))
  have scale(i:I):‖Z i (v i)‖=c i*d i:=by rw [show Z i (v i)=c i • (X i (v i)-X i (q i)) from rfl,norm_smul,Real.norm_of_nonneg (pos i).le,←dist_eq_norm]
  have height(i:I):|inner ℝ (Z i (v i)) n|=c i*|inner ℝ (X i (v i)-X i (q i)) n|:=by
    change |inner ℝ (c i • _) n|=_
    rw [real_inner_smul_left,abs_mul,abs_of_pos (pos i)]
  have zero:Tendsto d l (𝓝 0):=(conv.norm.div_atTop blow).congr' (Eventually.of_forall (fun i=>by rw [scale,mul_div_cancel_left₀ _ (pos i).ne']))
  have tilt:=((conv.inner tendsto_const_nhds).abs).eventually_lt (tendsto_const_nhds.mul conv.norm) cone
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul conv.norm).mul_const k) tendsto_const_nhds
  filter_upwards [conv.norm.eventually_const_lt beyond,zero.eventually_lt_const rp,tilt,seed,control] with i outer small equator lower est
  have inn:D/c i≤d i:=(div_le_iff₀ (pos i)).mpr (by rw [mul_comm,←scale];exact outer.le)
  have angle:|inner ℝ (X i (v i)-X i (q i)) n|≤γ*d i:=by
    rw [height,scale] at equator
    apply (mul_le_mul_iff_right₀ (pos i)).mp
    linarith only [show c i*|inner ℝ (X i (v i)-X i (q i)) n|<c i*(γ*d i) by simpa only [mul_left_comm] using equator]
  have bound:=est (v i) inn small angle
  have nonneg:0≤γ*‖Z i (v i)‖:=(abs_nonneg _).trans_lt (by
    change |inner ℝ (Z i (v i)) n|<γ*‖Z i (v i)‖
    exact equator) |>.le
  calc γ*‖Z i (v i)‖*k≤γ*‖Z i (v i)‖*(κ i (v i)/c i):=mul_le_mul_of_nonneg_left lower nonneg
       _=γ*d i*κ i (v i):=by rw [scale];field_simp [(pos i).ne']
       _≤1:=bound.le

/-- An actual moving core of macroscopic original sheets above a nonzero flat level
therefore controls limiting seeds at every pointed radius, with one aperture and one
finite inner cutoff. No convergence of curvatures is required. -/
theorem actual_macroscopic_graph_cores_on_any_nonzero_flat_level_have_a_pointed_equatorial_cone_excluding_all_large_radius_times_curvature_seeds :
    ∃γ>0,∀k:ℕ,2≤k → ∃τ>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop → Tendsto a atTop (𝓝 0) →
    ∀{S P:Set E3}(A:BlowdownRegularAtlas s a l S P),
    (∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃v:s.carrier,a i • coordinateToEuclidean (s.position v)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) v) →
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) →
    (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V) →
    (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) →
    ∀{z n:E3}{h:ℝ},z≠0 → inner ℝ z n=h → IsFlatBlowdownPlane A n h →
    ∀{L σ:ℝ},0<L → 0<σ → σ≤τ → ∀{C:ℝ},0<C →
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • s.position p
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃D>0,∀(q:ℕ→s.carrier)(c:ℕ→ℝ), (∀i,0<c i) → Tendsto c (l:Filter ℕ) atTop →
      Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z) →
      (∀ᶠ i in (l:Filter ℕ),∃b:ℝ,Nonempty (OriginalAnchoredBlowupGraph (X i) (Y i) (q i) (C/c i) L k σ b)) →
      ∀x:E3,D<‖x‖ → |inner ℝ x n|<γ*‖x‖ → ∀(v:ℕ→s.carrier){t:ℝ},
        Tendsto (fun i=>c i • (X i (v i)-X i (q i))) (l:Filter ℕ) (𝓝 x) →
        (∀ᶠ i in (l:Filter ℕ),t≤κ i (v i)/c i) → γ*‖x‖*t≤1:=by
  obtain ⟨γ,gp,angles⟩:=all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale
  refine ⟨γ,gp,?_⟩
  intro k turns
  obtain ⟨τ,tp,get⟩:=angles k turns
  refine ⟨τ,tp,?_⟩
  intro s N norm a l fine shr S P A singular regular hits miss z n h nz level flat L σ lp sp ss C cp X Y κ
  obtain ⟨D,dp,r,rp,ctrl⟩:=get s norm fine shr A singular regular hits miss nz level flat lp sp ss
  refine ⟨D*C,mul_pos dp cp,?_⟩
  intro q c pos blow location sheets
  apply reciprocal_curvature_on_all_intermediate_physical_radii_controls_every_actual_seed_in_the_entire_pointed_equatorial_cone X κ q c pos blow n rp
  filter_upwards [ctrl,location (ball_mem_nhds z rp),sheets] with i use loc g v innerBound outer cone
  obtain ⟨b,⟨G⟩⟩:=g
  exact use (q i) (mem_ball.mp loc) (div_pos cp (pos i)) G v (by simpa only [mul_div_assoc] using innerBound) outer cone
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reciprocal_curvature_on_all_intermediate_physical_radii_controls_every_actual_seed_in_the_entire_pointed_equatorial_cone
#print axioms TwoAxisHelicoid.Paper.actual_macroscopic_graph_cores_on_any_nonzero_flat_level_have_a_pointed_equatorial_cone_excluding_all_large_radius_times_curvature_seeds

