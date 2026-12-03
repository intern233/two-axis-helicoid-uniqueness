import TwoAxisHelicoid.PaperUniformRawNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- All original normal lines near a compact subset of a regular immersed limit parametrization approach the true limiting tangent planes uniformly. Multiple parameter points above one physical point are allowed. -/
theorem BlowdownRegularAtlas.uniform_tangent_planes_near_compact_parameter
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {K:Set ℂ} (cK:IsCompact K) (X V:ℂ→E3) (cx:ContinuousOn X K) (cv:∀ w∈K,ContinuousAt V w)
    (reg:∀ w∈K,X w∈L \ S)
    (normal:∀ w,∀ hw:w∈K,
      let v:=euclideanUnitChartNormal (A.patches (X w) (reg w hw)).position 0
      V w=v ∨ V w= -v) {ε:ℝ} (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ i in (l:Filter ℕ),∀ w∈K,∀ p:s.carrier,
      dist (a i • coordinateToEuclidean (s.position p)) (X w)<δ → coreNormalDistance (N p) (V w)<ε := by
  classical
  rcases K.eq_empty_or_nonempty with empty|nz
  · exact ⟨1,zero_lt_one,Eventually.of_forall (fun _ w hw=>False.elim (by rw [empty] at hw;exact hw))⟩
  obtain ⟨point,pointK⟩:=nz
  have inhabited:Nonempty s.carrier:=by
    obtain ⟨_,m,_⟩:=(hits (X point) (reg point pointK).1 univ univ_mem).exists
    exact ⟨m⟩
  let : Nonempty s.carrier:=inhabited
  let Z:=fun w:ℂ=>(X w,w)
  let T:=fun (i:ℕ) (q:s.carrier × ℂ)=>(a i • coordinateToEuclidean (s.position q.1),q.2)
  let P:=fun (_:ℕ) (q:s.carrier × ℂ)=>coreNormalDistance (N q.1) (V q.2)<ε
  have kc:IsCompact (Z '' K):=cK.image_of_continuousOn (cx.prodMk continuousOn_id)
  have seq (z:E3 × ℂ) (hz:z∈Z '' K) (q:ℕ→s.carrier × ℂ) (cl:Tendsto (fun i=>T i (q i)) (l:Filter ℕ) (𝓝 z)):
      ∀ᶠ i in (l:Filter ℕ),P i (q i):=by
    obtain ⟨w,hw,rfl⟩:=hz
    let v:=euclideanUnitChartNormal (A.patches (X w) (reg w hw)).position 0
    change Tendsto (fun i=>(a i • coordinateToEuclidean (s.position (q i).1),(q i).2)) (l:Filter ℕ) (𝓝 (X w,w)) at cl
    obtain ⟨positionLimit,parameterLimit⟩:=(Prod.tendsto_iff _ _).mp cl
    obtain ⟨σ,sg,nl⟩:=regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside (reg w hw) (p:=fun i=>(q i).1) positionLimit
    have vl:Tendsto (fun i=>V (q i).2) (l:Filter ℕ) (𝓝 (V w)):=(cv w hw).tendsto.comp parameterLimit
    have sign:σ • v=V w ∨ σ • v= -V w:=by
      have orient:V w=v ∨ V w= -v:=normal w hw
      rcases orient with orient|orient <;> rcases sg with rfl|rfl <;> simp [orient]
    change Tendsto (fun i=>N (q i).1) (l:Filter ℕ) (𝓝 (σ • v)) at nl
    rcases sign with plus|minus
    · rw [plus] at nl
      have dl:= (nl.sub vl).norm
      rw [sub_self,norm_zero] at dl
      filter_upwards [dl (Iio_mem_nhds ep)] with i h
      exact (min_le_left _ _).trans_lt h
    · rw [minus] at nl
      have dl:= (nl.add vl).norm
      rw [neg_add_cancel,norm_zero] at dl
      filter_upwards [dl (Iio_mem_nhds ep)] with i h
      exact (min_le_right _ _).trans_lt h
  obtain ⟨δ,dp,ev⟩:=uniform_neighborhood_of_converging_seeds l hfiner T P kc seq
  refine ⟨δ,dp,ev.mono ?_⟩
  intro i h w hw p dist'
  apply h (Z w) ⟨w,hw,rfl⟩ (p,w)
  change dist (a i • coordinateToEuclidean (s.position p),w) (X w,w)<δ
  rw [Prod.dist_eq,dist_self,max_lt_iff]
  exact ⟨dist',dp⟩

end TwoAxisHelicoid.Paper
