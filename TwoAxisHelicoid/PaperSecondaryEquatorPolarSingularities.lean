import TwoAxisHelicoid.PaperSecondaryEquatorialGridCurvature
import TwoAxisHelicoid.PaperEquatorialGridAngularSeparation
import TwoAxisHelicoid.PaperEquatorNormalsDetermineFlatAtlas
import TwoAxisHelicoid.PaperFlatPlaneSecondaryScaleDiagonal
import TwoAxisHelicoid.PaperNonzeroEquatorialGrid
import TwoAxisHelicoid.PaperEquatorialGridSubsequenceWitnesses
import TwoAxisHelicoid.PaperRawNormalAxisUniquePositiveLeaf
import TwoAxisHelicoid.TwoAxisQuadraticDecayDichotomy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Diagonal further dilations through any prescribed support samples
preserve the original equatorial plane. Every nonzero secondary singularity
is uniformly separated in angle from this plane. -/
theorem raw_isolated_axis_secondary_equator_and_polar_singularities
    (s:PaperSurface)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (m:E3) (flat:IsFlatBlowdownPlane A m 0)
    (ρ:ℕ→ℝ)(rp:∀i,0<ρ i)(y:ℕ→E3)(belongs:∀i,ρ i • y i∈L)
    {v:E3}(yl:Tendsto y atTop (𝓝 v))
    (good:ℕ→ℕ→Prop)(event:∀i,∀ᶠ j in (l:Filter ℕ),good i j):
    ∃(j φ:ℕ→ℕ)(u:Ultrafilter ℕ)(S₁ L₁:Set E3),
      let b(k:ℕ):=a (j (φ k))/ρ (φ k)
      ∃B:BlowdownRegularAtlas s b u S₁ L₁,Tendsto j atTop atTop ∧ StrictMono φ ∧ (∀i,good i (j i)) ∧
        Tendsto b atTop (𝓝 0) ∧ (u:Filter ℕ)≤atTop ∧ 0∈S₁ ∧ IsClosed L₁ ∧ IsFlatBlowdownPlane B m 0 ∧ v∈L₁ ∧
        (∃μ:ℝ,0<μ ∧ ∀z∈S₁,μ*‖z‖ ≤ |inner ℝ z m|) ∧
        (∀x∈S₁,∀V∈𝓝 x,∀K:ℝ,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q=>b k • s.position q) p) ∧
        (∀x∉S₁,∃V∈𝓝 x,∃H:ℝ,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q=>b k • s.position q) p≤H) ∧
        (∀x∈L₁,∀V∈𝓝 x,∀ᶠ k in atTop,∃p:s.carrier,b k • coordinateToEuclidean (s.position p)∈V) ∧
        (∀x∉L₁,∃V∈𝓝 x,∀ᶠ k in atTop,∀p:s.carrier,b k • coordinateToEuclidean (s.position p)∉V):=by
  obtain ⟨g,gp,gn,dense⟩:=exists_dense_nonzero_equatorial_grid flat.1
  let e(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have ep(i:ℕ):0<e i:=by dsimp [e];positivity
  let X(k:ℕ)(p:s.carrier):=a k • coordinateToEuclidean (s.position p)
  obtain ⟨δ,dp,dl,ctrl⟩:=raw_isolated_flat_plane_angular_curvature s A finer shrinks regular hits outside iso
  let cap(i j:ℕ):Prop:=∀k ≤ i,∀p:s.carrier,
    dist ((a j/ρ i) • coordinateToEuclidean (s.position p)) (g k)<δ*‖g k‖ →
      surfaceCurvatureScale (fun t=>(a j/ρ i) • s.position t) p≤32/‖g k‖
  have cf(i:ℕ):∀ᶠ j in (l:Filter ℕ),cap i j:=
    secondary_grid_finite_curvature_witnesses s A.positive m (fun y yn ht=>ctrl m flat y yn (by rw [ht,abs_zero];positivity))
      g gp gn ρ rp i
  let req(i j:ℕ):=good i j ∧ cap i j ∧ ∃p:s.carrier,dist (X j p) (ρ i • y i)<ρ i*e i
  have tail(i:ℕ):∀ᶠ j in (l:Filter ℕ),req i j:=(event i).and ((cf i).and (finer (hits _ (belongs i)
    (ball (ρ i • y i) (ρ i*e i)) (ball_mem_nhds _ (mul_pos (rp i) (ep i))))))
  obtain ⟨j,jl,chosen,pos,shrink,grid⟩:=A.select_equatorial_secondary_scale_diagonal finer shrinks iso regular hits outside
    N unit orth flat ρ rp g gp gn req tail
  let a₁(i:ℕ):=a (j i)/ρ i
  obtain ⟨φ,S₁,L₁,u,mono,_,cl,zS,_,f₁,bl,reg,hit,away,⟨B⟩,_⟩:=paper_raw_blowdown_regular_atlas s a₁ pos shrink
  have φl:=mono.tendsto_atTop
  have sh:Tendsto (a₁ ∘ φ) atTop (𝓝 0):=shrink.comp φl

  have w:=equatorial_original_witnesses_on_every_subsequence
    (fun i (p:s.carrier)=>a₁ i • coordinateToEuclidean (s.position p)) N m g dense grid φ φl
  have gaps(z:E3)(hz:z∈S₁)(k:ℕ):δ*‖g k‖≤dist z (g k):=by
    by_contra! n
    have nb:ball (g k) (δ*‖g k‖)∈𝓝 z:=isOpen_ball.mem_nhds (mem_ball.mpr n)
    obtain ⟨t,⟨p,hp,large⟩,kt⟩:=((bl z hz _ nb (32/‖g k‖)).and (φl.eventually (eventually_ge_atTop k))).exists
    exact large.not_ge ((chosen (φ t)).2.1 k kt p (mem_ball.mp hp))
  have angular(z:E3)(hz:z∈S₁):δ/8*‖z‖ ≤ |inner ℝ z m|:=
    angular_separation_of_equatorial_grid_balls m flat.1 g dense dp dl z (gaps z hz)
  have gr:g 0∉S₁:=by
    intro member
    have bound:=angular _ member
    rw [gp,abs_zero] at bound
    exact (mul_pos (by positivity : 0<δ/8) (norm_pos_iff.mpr (gn 0))).not_ge bound
  have plane:=B.flat_plane_of_original_normal_approximations f₁ reg hit away N unit orth flat.1 ⟨_,gr,gp 0⟩
    (fun x h r ε rp ep=>f₁ (w x h r ε rp ep))
  choose p tag using fun i=>(chosen i).2.2
  have near(i:ℕ):dist (a₁ i • coordinateToEuclidean (s.position (p i))) (y i)<e i:=by
    have h:=tag i
    have eq:ρ i • (a₁ i • coordinateToEuclidean (s.position (p i)))=X (j i) (p i):=by
      rw [smul_smul,show ρ i*a₁ i=a (j i) by dsimp [a₁];field_simp [(rp i).ne']]
    rw [←eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos (rp i)] at h
    exact lt_of_mul_lt_mul_left h (rp i).le
  have close:Tendsto (fun i=>dist (a₁ i • coordinateToEuclidean (s.position (p i))) (y i)) atTop (𝓝 0):=
    squeeze_zero (fun _=>dist_nonneg) (fun i=>(near i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have cv:Tendsto (fun i=>a₁ i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 v):=yl.congr_dist (by simpa only [dist_comm] using close)
  have vL:v∈L₁:=by
    by_contra miss
    obtain ⟨V,nb,off⟩:=away v miss
    obtain ⟨k,yes,no⟩:=(((cv.comp φl).eventually nb).and off).exists
    exact no (p (φ k)) yes
  exact ⟨j,φ,u,S₁,L₁,B,jl,mono,fun i=>(chosen i).1,sh,f₁,zS,cl,plane,vL,⟨δ/8,by positivity,angular⟩,bl,reg,hit,away⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_isolated_axis_secondary_equator_and_polar_singularities
