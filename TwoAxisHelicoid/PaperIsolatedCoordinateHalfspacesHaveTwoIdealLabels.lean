import TwoAxisHelicoid.PaperEntireSingleRegionHasIdealLabel
import TwoAxisHelicoid.PaperActualThirdHalfturnFreeIdealAction
import TwoAxisHelicoid.PaperRawNormalAxisUniquePositiveLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- If a coordinate plane transverse to an original axis is the central
flat plane of an isolated-origin blowdown, all samples on its entire
positive halfspace carry one actual ideal label, and all samples on its
entire negative halfspace carry a different one. -/
theorem isolated_coordinate_halfspaces_have_two_distinct_ideal_labels
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    (d:OpenPartialHomeomorph M ℂ)(hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ){r R:ℝ}(rp:0<r)(rr:r<R)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (escape:∀ K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (iso:P⊆{0})
    (blowup : ∀ x ∈ P, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉P,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (m:E3)(axis:m=e1∨m=e3)(flat:IsFlatBlowdownPlane A m 0) :
    ∃u v:RoundEndIdealCircle r,u≠v ∧ ∀(x:E3)(q:ℕ→s.carrier),
      Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x) →
      (0 < inner ℝ x m → Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (u:ℂ))) ∧
      (inner ℝ x m<0 → Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (v:ℂ))):=by
  let _:=S
  have ax:x1Axis⊆M:=by rintro _ ⟨t,rfl⟩;obtain ⟨p,hp⟩:=horizontal t;exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  have az:x3Axis⊆M:=by rintro _ ⟨t,rfl⟩;obtain ⟨p,hp⟩:=vertical t;exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  obtain ⟨reg,_,side,_,_,_,_,_,_⟩:=isolated_origin_normal_original_axis_determines_invariant_nonflat_single_leaf
    s horizontal vertical finer shrinks A iso blowup regular hits outside _ nc unit orth m axis flat
  have upper:=raw_isolated_normal_original_axis_has_exactly_one_positive_leaf s horizontal vertical
    finer shrinks A iso blowup regular hits outside _ nc unit orth m axis flat
  have off(x:E3)(hx:x∈A.leaf m):x≠0:=by
    intro eq;have h:0 < inner ℝ x m:=(side x hx).1;simp [eq] at h
  obtain ⟨u,label⟩:=actual_connected_single_sheet_has_common_round_ideal_label s hs j jp normal hS
    d hd core rp target lim finer (shrinks.mono_left finer) A (A.leaf_isPathConnected m).isConnected.isPreconnected
    (A.leaf_subset_regular reg) off (fun x hx=>regular x (A.leaf_subset_regular reg hx).2) hits outside
    (fun x hx=>(side x hx).2) ⟨m,A.mem_leaf_self m⟩
  obtain ⟨h,B,act,free,angle⟩:=actual_third_halfturn_moves_every_round_ideal_label ⟨s,hs⟩ normal hS ax az
    d rp rr hd core target lim escape
  refine ⟨u,B.symm u,fun eq=>free u ((congrArg B eq).trans (B.apply_symm_apply u)),?_⟩
  have node(x:E3)(q:ℕ→s.carrier)(hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x))
      (sx:0 < inner ℝ x m):Tendsto (fun i=>d (j (q i))) (l:Filter ℕ) (𝓝 (u:ℂ)):=by
    have inL:x∈L:=by
      by_contra miss
      obtain ⟨V,nv,all⟩:=outside x miss
      obtain ⟨i,avoid,touch⟩:=(Filter.Eventually.and (finer all) (hit.eventually nv)).exists
      exact avoid (q i) touch
    exact label x (upper ▸ ⟨inL,sx⟩) q hit
  intro x q hit
  refine ⟨node x q hit,?_⟩
  intro sx
  let γ:=fun i=>j (q i)
  let q':=fun i=>j.symm (h (γ i))
  have pos(i:ℕ):a i • coordinateToEuclidean (s.position (q' i))=halfTurnY_E3 (a i • coordinateToEuclidean (s.position (q i))):=by
    rw [←jp]
    simp only [q',Homeomorph.apply_symm_apply,act,γ,jp,map_smul]
  have hit':Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q' i))) (l:Filter ℕ) (𝓝 (halfTurnY_E3 x)):=by
    simp only [pos]
    exact halfTurnY_E3.continuous.continuousAt.tendsto.comp hit
  have rev:halfTurnY_E3 m= -m:=by
    rcases axis with rfl|rfl
    · rw [e1,halfTurnY_E3_coord,←map_neg];congr 1;ext i;fin_cases i <;> norm_num [halfTurnY]
    · rw [e3,halfTurnY_E3_coord,←map_neg];congr 1;ext i;fin_cases i <;> norm_num [halfTurnY]
  have flip:=halfTurnY_E3.inner_map_map x m
  rw [rev,inner_neg_right] at flip
  have positive:0 < inner ℝ (halfTurnY_E3 x) m:=by linarith
  have read:=node _ q' hit' positive
  have hitγ:Tendsto (fun i=>a i • (γ i:E3)) (l:Filter ℕ) (𝓝 x):=by simpa only [γ,jp] using hit
  have xn:x≠0:=by intro e;simp [e] at sx
  have far:=nonzero_spatial_blowdown_samples_tendsto_cocompact A.positive (shrinks.mono_left finer) xn hitγ
  obtain ⟨w,readw⟩:=escaping_material_ultrafilter_has_round_ideal_label d lim l γ far
  have readB:Tendsto (fun i=>d (j (q' i))) (l:Filter ℕ) (𝓝 (B w:ℂ)):=by
    simp only [q',Homeomorph.apply_symm_apply]
    exact angle (l:Filter ℕ) γ far w readw
  have eq:B w=u:=Subtype.ext (tendsto_nhds_unique readB read)
  have eql:w=B.symm u:=(B.symm_apply_apply w).symm.trans (congrArg B.symm eq)
  rw [←eql]
  exact readw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_coordinate_halfspaces_have_two_distinct_ideal_labels
