import TwoAxisHelicoid.TubeCatenoidChain

/-!
# h-almost monotone catenoid chains (CM I, Corollary A.10)

Colding–Minicozzi I (`external-search/colding-minicozzi-off-axis.txt`) define, l. 282–283:
"A curve γ is h-almost monotone if given y ∈ γ, then B₄ₕ(y) ∩ γ has only one component
which intersects B₂ₕ(y)."  The proof of Corollary A.10 (l. 2105–2117) says the chained
curve is h-almost monotone "in the sense that if y ∈ ν, then B₄ₕ(y) ∩ ν has only one
component which intersects B₂ₕ(y)".

* `catenoid_monotone_curve ν h` is this definition for a subset `ν` of a metric space, and
  `catenoid_monotone_curve_iff` checks it against CM's wording ("only one component").
  `catenoid_monotone_param F S h` is the parametrized version: components are taken in the
  parameter set `S` and balls are pulled back by `F`.  It implies the image version
  (`catenoid_monotone_param_image`), and it is the version Step 1 of Prop. I.0.16 consumes
  (`catenoid_monotone_param_component`).
* `catenoid_monotone_tight F S R`: between two of its points `p`, `q` the curve stays in
  `B(F p, 2R + |F q - F p|)`, inside one component.  It implies h-almost monotonicity for
  every `h ≥ R` (`catenoid_monotone_tight_param`) and also covers ratios other than CM's
  `2h`/`4h`, which their applications need when the constants are made precise.
* `catenoid_monotone_chain_tight`, `catenoid_monotone_chain`: a chain of connected pieces,
  the `k`-th in the `R`-ball about `e k`, consecutive pieces meeting, and centres in order
  along segments, is monotone at scale `R` and so h-almost monotone for every `h ≥ R`.  With
  the centres in order, the distance from a fixed point is quasi-convex along the chain, so
  the sub-chain between two pieces stays in the ball.
* `catenoid_monotone_chain_pieces`: the construction of `catenoid_segment_chain_curve`
  (TubeCatenoidChain), keeping track of the pieces.
* `catenoid_monotone_segment_chain_curve`: the h-almost monotone refinement of
  `catenoid_segment_chain_curve`, monotone at scale `4B` and h-almost monotone for every
  `h ≥ 4B`, in the parameter and the image form.
* `catenoid_monotone_corollary_A10`: CM's Corollary A.10 in CM's form, with `h = 4B`.  The
  slab is `|x₃ - w₃| ≤ r/100` in place of `2βₐh`, and the start and end radius is `r < h/4`.
  It gives a curve from a point near `p` to a point near `q` inside the `4B`-tube about the
  segment `[p,q]`, h-almost monotone for every `h ≥ 4B`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric

/-- **CM's h-almost monotone curves** (CM I l. 282–283, l. 2116–2117): for every `y ∈ ν`,
every point of `ν` within `2h` of `y` lies in the component of `ν ∩ B₄ₕ(y)` through `y`.
Equivalently, only one component of `B₄ₕ(y) ∩ ν` meets `B₂ₕ(y)`
(`catenoid_monotone_curve_iff`). -/
def catenoid_monotone_curve {E : Type*} [PseudoMetricSpace E] (ν : Set E) (h : ℝ) : Prop :=
  ∀ y∈ν, ∀ x∈ν, dist x y<2*h → x∈connectedComponentIn (ν∩ball y (4*h)) y

/-- **Parametrized h-almost monotone curves.** For a parameter set `S` and a map `F`, the
point `q ∈ S` with `F q ∈ B₂ₕ(F p)` lies in the component of `S ∩ F⁻¹ B₄ₕ(F p)` through
`p`. -/
def catenoid_monotone_param {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → E) (S : Set X) (h : ℝ) : Prop :=
  ∀ p∈S, ∀ q∈S, dist (F q) (F p)<2*h → q∈connectedComponentIn (S∩F⁻¹' ball (F p) (4*h)) p

/-- The definition agrees with CM's wording: for `h > 0` and every `y ∈ ν`, the set of
components of `ν ∩ B₄ₕ(y)` that meet `B₂ₕ(y)` is a subsingleton. -/
theorem catenoid_monotone_curve_iff {E : Type*} [PseudoMetricSpace E] {ν : Set E} {h : ℝ}
    (positive : 0<h) :
    catenoid_monotone_curve ν h ↔ ∀ y∈ν, {C : Set E | ∃ x∈ν∩ball y (4*h),
      connectedComponentIn (ν∩ball y (4*h)) x=C ∧ (C∩ball y (2*h)).Nonempty}.Subsingleton := by
  constructor
  · intro mono y hy
    have toY : ∀ C∈{C : Set E | ∃ x∈ν∩ball y (4*h),
        connectedComponentIn (ν∩ball y (4*h)) x=C ∧ (C∩ball y (2*h)).Nonempty},
        C=connectedComponentIn (ν∩ball y (4*h)) y := by
      rintro C ⟨x,_,rfl,w,wC,wBall⟩
      have wν : w∈ν := (connectedComponentIn_subset _ _ wC).1
      exact (connectedComponentIn_eq wC).trans
        (connectedComponentIn_eq (mono y hy w wν wBall)).symm
    intro C₁ h₁ C₂ h₂
    exact (toY C₁ h₁).trans (toY C₂ h₂).symm
  · intro single y hy x hx close
    have yIn : y∈ν∩ball y (4*h) := ⟨hy,mem_ball_self (by linarith)⟩
    have xIn : x∈ν∩ball y (4*h) := ⟨hx,by rw [mem_ball]; linarith⟩
    have memX : connectedComponentIn (ν∩ball y (4*h)) x∈{C : Set E | ∃ x∈ν∩ball y (4*h),
        connectedComponentIn (ν∩ball y (4*h)) x=C ∧ (C∩ball y (2*h)).Nonempty} :=
      ⟨x,xIn,rfl,x,mem_connectedComponentIn xIn,close⟩
    have memY : connectedComponentIn (ν∩ball y (4*h)) y∈{C : Set E | ∃ x∈ν∩ball y (4*h),
        connectedComponentIn (ν∩ball y (4*h)) x=C ∧ (C∩ball y (2*h)).Nonempty} :=
      ⟨y,yIn,rfl,y,mem_connectedComponentIn yIn,mem_ball_self (by linarith)⟩
    rw [← single y hy memX memY]
    exact mem_connectedComponentIn xIn

/-- The parametrized property implies CM's property for the image curve. -/
theorem catenoid_monotone_param_image {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {F : X → E} (continuousF : Continuous F) {S : Set X} {h : ℝ}
    (mono : catenoid_monotone_param F S h) : catenoid_monotone_curve (F '' S) h := by
  rintro _ ⟨p,pS,rfl⟩ _ ⟨q,qS,rfl⟩ close
  have qC := mono p pS q qS close
  have pC : p∈connectedComponentIn (S∩F⁻¹' ball (F p) (4*h)) p :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,qC⟩)
  have sub : F '' connectedComponentIn (S∩F⁻¹' ball (F p) (4*h)) p⊆
      F '' S∩ball (F p) (4*h) := by
    rintro _ ⟨w,wC,rfl⟩
    have w' := connectedComponentIn_subset _ _ wC
    exact ⟨mem_image_of_mem F w'.1,w'.2⟩
  exact (isPreconnected_connectedComponentIn.image F continuousF.continuousOn
    ).subset_connectedComponentIn (mem_image_of_mem F pC) sub (mem_image_of_mem F qC)

/-- **How Prop. I.0.16, Step 1 uses almost monotonicity.** A point `q` of an h-almost
monotone curve with `F q ∈ B₂ₕ(F p)` lies in the component through `p` of any `O` that
contains `F⁻¹ B₄ₕ(F p)`. In CM, `O = B₈ₕ(z_b) ∩ Σ` and `p = zᵢ`, so the level points of `νᵢ`
lie in `Sᵢ`. -/
theorem catenoid_monotone_param_component {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {F : X → E} {S : Set X} {h : ℝ}
    (mono : catenoid_monotone_param F S h) {p q : X} (pS : p∈S) (qS : q∈S)
    (close : dist (F q) (F p)<2*h) {O : Set X} (inside : F⁻¹' ball (F p) (4*h)⊆O) :
    q∈connectedComponentIn O p :=
  connectedComponentIn_mono p (inter_subset_right.trans inside) (mono p pS q qS close)

/-- **Chain monotonicity at scale `R`.** For `p q ∈ S`, the point `q` lies in the component
through `p` of `S ∩ F⁻¹ B(F p, 2R + |F q - F p|)`. So `p` and `q` are joined inside `S` without
leaving the ball `B(F p, 2R + |F q - F p|)`. This is what the chain construction gives. It
implies h-almost monotonicity for every `h ≥ R` (`catenoid_monotone_tight_param`). It also
covers ratios other than CM's `2h`/`4h`. -/
def catenoid_monotone_tight {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → E) (S : Set X) (R : ℝ) : Prop :=
  ∀ p∈S, ∀ q∈S, q∈connectedComponentIn (S∩F⁻¹' ball (F p) (2*R+dist (F q) (F p))) p

/-- Chain monotonicity at scale `R` gives h-almost monotonicity for every `h ≥ R`. -/
theorem catenoid_monotone_tight_param {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {F : X → E} {S : Set X} {R h : ℝ}
    (tight : catenoid_monotone_tight F S R) (scale : R≤h) : catenoid_monotone_param F S h :=
  fun p pS q qS close => connectedComponentIn_mono p
    (inter_subset_inter_right S (preimage_mono (ball_subset_ball (by linarith))))
    (tight p pS q qS)

/-- The tight form of `catenoid_monotone_param_component`. The curve between `p` and `q`
stays in the component through `p` of any `O ⊇ F⁻¹ B(F p, 2R + |F q - F p|)`. With `R` small,
this fixes CM's constants in Lemma I.0.11, Step 2. There the level points of `νᵢ` can be up
to about `3.7h` from `yᵢ`, beyond the reach of the `2h`/`4h` definition. -/
theorem catenoid_monotone_tight_component {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {F : X → E} {S : Set X} {R : ℝ}
    (tight : catenoid_monotone_tight F S R) {p q : X} (pS : p∈S) (qS : q∈S) {O : Set X}
    (inside : F⁻¹' ball (F p) (2*R+dist (F q) (F p))⊆O) : q∈connectedComponentIn O p :=
  connectedComponentIn_mono p (inter_subset_right.trans inside) (tight p pS q qS)

/-- **Chains are monotone at their scale.** Let the pieces `T 0, …, T n` be preconnected,
with consecutive pieces meeting. Let `F` map the `k`-th piece into the `R`-ball about `e k`,
and let every centre `e k` lie on the segment between `e i` and `e j` for `i ≤ k ≤ j`. Then
the union of the pieces is monotone at scale `R`. -/
theorem catenoid_monotone_chain_tight {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E} {T : ℕ → Set X} {e : ℕ → E} {n : ℕ}
    {R : ℝ} (pieces : ∀ i≤n, IsPreconnected (T i))
    (links : ∀ i<n, (T i∩T (i+1)).Nonempty)
    (near : ∀ i≤n, ∀ x∈T i, dist (F x) (e i)<R)
    (between : ∀ i k j, i≤k → k≤j → j≤n → e k∈segment ℝ (e i) (e j)) :
    catenoid_monotone_tight F (⋃ i∈Iic n, T i) R := by
  intro p pS q qS
  obtain ⟨j,jn,pT⟩ := mem_iUnion₂.mp pS
  obtain ⟨i,iN,qT⟩ := mem_iUnion₂.mp qS
  rw [mem_Iic] at jn iN
  have bn : max i j≤n := max_le iN jn
  have preconnectedU : IsPreconnected (⋃ k∈Icc (min i j) (max i j), T k) := by
    refine IsPreconnected.biUnion_of_chain ordConnected_Icc
      (fun k hk => pieces k (hk.2.trans bn)) ?_
    intro k _ hk'
    have succ := hk'.2
    rw [Order.succ_eq_add_one] at succ
    have small : k<n := by omega
    rw [Order.succ_eq_add_one]
    exact links k small
  have centreI : dist (e i) (F p)<R+dist (F q) (F p) := by
    have q₁ := near i iN q qT
    have t := dist_triangle (e i) (F q) (F p)
    rw [dist_comm] at q₁
    linarith
  have centreJ : dist (e j) (F p)<R+dist (F q) (F p) := by
    have p₁ := near j jn p pT
    have nonneg := dist_nonneg (x:=F q) (y:=F p)
    rw [dist_comm] at p₁
    linarith
  have centre : ∀ m, (m=i ∨ m=j) → e m∈ball (F p) (R+dist (F q) (F p)) := by
    rintro m (hm | hm) <;> rw [hm]
    · exact centreI
    · exact centreJ
  have inside : (⋃ k∈Icc (min i j) (max i j), T k)⊆
      (⋃ i∈Iic n, T i)∩F⁻¹' ball (F p) (2*R+dist (F q) (F p)) := by
    intro x hx
    obtain ⟨k,hk,xT⟩ := mem_iUnion₂.mp hx
    have kn : k≤n := hk.2.trans bn
    refine ⟨mem_iUnion₂.mpr ⟨k,mem_Iic.mpr kn,xT⟩,?_⟩
    have ek : e k∈ball (F p) (R+dist (F q) (F p)) :=
      (convex_ball (F p) (R+dist (F q) (F p))).segment_subset
        (centre _ (min_choice i j)) (centre _ (max_choice i j)) (between _ k _ hk.1 hk.2 bn)
    have xk := near k kn x xT
    rw [mem_ball] at ek
    show dist (F x) (F p)<2*R+dist (F q) (F p)
    calc dist (F x) (F p)≤dist (F x) (e k)+dist (e k) (F p) := dist_triangle _ _ _
      _<R+(R+dist (F q) (F p)) := add_lt_add xk ek
      _=2*R+dist (F q) (F p) := by ring
  have pU : p∈⋃ k∈Icc (min i j) (max i j), T k :=
    mem_iUnion₂.mpr ⟨j,⟨min_le_right i j,le_max_right i j⟩,pT⟩
  have qU : q∈⋃ k∈Icc (min i j) (max i j), T k :=
    mem_iUnion₂.mpr ⟨i,⟨min_le_left i j,le_max_left i j⟩,qT⟩
  exact preconnectedU.subset_connectedComponentIn pU inside qU

/-- **Chains are almost monotone.** Under the hypotheses of `catenoid_monotone_chain_tight`,
the union of the pieces is h-almost monotone for every `h ≥ R`. -/
theorem catenoid_monotone_chain {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : X → E} {T : ℕ → Set X} {e : ℕ → E} {n : ℕ} {R h : ℝ}
    (scale : R≤h) (pieces : ∀ i≤n, IsPreconnected (T i))
    (links : ∀ i<n, (T i∩T (i+1)).Nonempty)
    (near : ∀ i≤n, ∀ x∈T i, dist (F x) (e i)<R)
    (between : ∀ i k j, i≤k → k≤j → j≤n → e k∈segment ℝ (e i) (e j)) :
    catenoid_monotone_param F (⋃ i∈Iic n, T i) h :=
  catenoid_monotone_tight_param (catenoid_monotone_chain_tight pieces links near between) scale

/-- **The catenoid chain with its pieces.** This is the construction of
`catenoid_segment_chain_curve`, keeping track of the pieces. The curve is a path whose range
is the union of the pieces `T 0, …, T n`. Each piece is preconnected and lies in the
`4B`-ball about its centre, consecutive pieces meet, and the endpoint lies in the last
piece. -/
theorem catenoid_monotone_chain_pieces {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {χ : Schoenflies.Plane → M}
    (parameter : IsOpenEmbedding χ) (rangeχ : range χ=interior K) {c : ℕ → Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : r<B) (n : ℕ)
    (thin : ∀ i≤n,∀ q,|(Y (χ q)-c i) 2|≤r/100)
    (edge : ∀ i≤n,∀ q∈frontier K,4*B<‖coordinateToEuclidean (Y q-c i)‖)
    (step : ∀ i<n,‖coordinateToEuclidean (c (i+1)-c i)‖≤B-r)
    {a : Schoenflies.Plane} (start : ‖coordinateToEuclidean (Y (χ a)-c 0)‖<r) :
    ∃ b : Schoenflies.Plane,‖coordinateToEuclidean (Y (χ b)-c n)‖<r ∧
      ∃ γ : Path a b, ∃ T : ℕ → Set Schoenflies.Plane, range γ=⋃ i∈Iic n, T i ∧ b∈T n ∧
        (∀ i≤n, IsPreconnected (T i)) ∧ (∀ i<n, (T i∩T (i+1)).Nonempty) ∧
        ∀ i≤n, ∀ x∈T i, ‖coordinateToEuclidean (Y (χ x)-c i)‖<4*B := by
  induction n with
  | zero =>
    refine ⟨a,start,Path.refl a,fun _ => {a},?_,mem_singleton a,
      fun _ _ => isPreconnected_singleton,fun i hi => absurd hi (Nat.not_lt_zero i),?_⟩
    · rw [Path.refl_range]
      ext x
      simp
    · intro i hi x hx
      obtain rfl : i=0 := by omega
      obtain rfl : x=a := hx
      exact start.trans (by linarith)
  | succ n ih =>
    obtain ⟨b,hb,γ,T,rangeγ,bT,pieces,links,near⟩ := ih
      (fun i hi => thin i (hi.trans (Nat.le_succ n)))
      (fun i hi => edge i (hi.trans (Nat.le_succ n)))
      (fun i hi => step i (hi.trans (Nat.lt_succ_self n)))
    -- the current point lies in the next catenoid sublevel
    have close : ‖coordinateToEuclidean (Y (χ b)-c (n+1))‖<B := by
      have tri : ‖coordinateToEuclidean (Y (χ b)-c (n+1))‖≤
          ‖coordinateToEuclidean (Y (χ b)-c n)‖+‖coordinateToEuclidean (c (n+1)-c n)‖ := by
        rw [show Y (χ b)-c (n+1)=(Y (χ b)-c n)-(c (n+1)-c n) by abel,map_sub]
        exact norm_sub_le _ _
      have st := step n (Nat.lt_succ_self n)
      linarith
    have inside : catenoidLeafScale (Y (χ b)-c (n+1))<B :=
      (catenoidLeafScale_le_physical_norm _).trans_lt close
    have thinN := thin (n+1) le_rfl
    have compact := compact_catenoid_sublevel_component continuousY compactK parameter rangeχ
      positive gap thinN (edge (n+1) le_rfl) b
    obtain ⟨b',hb'C,hb'⟩ := minimal_plane_catenoid_component_reaches_inner continuousY regular
      minimal parameter positive gap thinN inside compact
    -- the component is open, connected and path-connected
    let C := connectedComponentIn
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c (n+1))<B} b
    have sets : {q : Schoenflies.Plane | truncatedCatenoidLevel r (Y (χ q)-c (n+1))<B}=
        {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c (n+1))<B} := by
      ext q
      exact truncated_catenoid_sublevel gap _
    have continuousL : Continuous (fun q : Schoenflies.Plane =>
        truncatedCatenoidLevel r (Y (χ q)-c (n+1))) :=
      continuous_truncated_catenoid_on_slab
        ((continuousY.comp parameter.continuous).sub continuous_const) positive thinN
    have openC : IsOpen C := by
      have h : IsOpen (connectedComponentIn
          {q : Schoenflies.Plane | truncatedCatenoidLevel r (Y (χ q)-c (n+1))<B} b) :=
        (isOpen_lt continuousL continuous_const).connectedComponentIn
      rwa [sets] at h
    have connectedC : IsConnected C := isConnected_connectedComponentIn_iff.mpr inside
    have pathC : IsPathConnected C := (openC.isConnected_iff_isPathConnected).mp connectedC
    obtain ⟨δ,hδ⟩ := pathC.joinedIn b (mem_connectedComponentIn inside) b' hb'C
    have spatial : ∀ x∈C, ‖coordinateToEuclidean (Y (χ x)-c (n+1))‖<4*B := fun x hx =>
      thin_slab_catenoid_sublevel_spatial_bound positive gap (thinN x)
        (connectedComponentIn_subset _ _ hx).le
    -- the new piece is the range of `δ`
    let T' : ℕ → Set Schoenflies.Plane := fun i => if i≤n then T i else range δ
    have early : ∀ i≤n, T' i=T i := fun i hi => ite_eq_left hi
    have late : T' (n+1)=range δ := ite_eq_right (by omega)
    refine ⟨b',hb',γ.trans δ,T',?_,?_,?_,?_,?_⟩
    · rw [Path.trans_range,rangeγ]
      ext x
      simp only [mem_union,mem_iUnion,mem_Iic,exists_prop]
      constructor
      · rintro (⟨i,hi,hx⟩ | hx)
        · refine ⟨i,hi.trans (Nat.le_succ n),?_⟩
          rw [early i hi]
          exact hx
        · refine ⟨n+1,le_rfl,?_⟩
          rw [late]
          exact hx
      · rintro ⟨i,hi,hx⟩
        by_cases small : i≤n
        · rw [early i small] at hx
          exact Or.inl ⟨i,small,hx⟩
        · have last : i=n+1 := by omega
          rw [last,late] at hx
          exact Or.inr hx
    · rw [late]
      exact ⟨1,δ.target⟩
    · intro i hi
      by_cases small : i≤n
      · rw [early i small]
        exact pieces i small
      · have last : i=n+1 := by omega
        rw [last,late]
        exact isPreconnected_range δ.continuous
    · intro i hi
      by_cases last : i=n
      · rw [last,early n le_rfl,late]
        exact ⟨b,bT,⟨0,δ.source⟩⟩
      · have small : i<n := by omega
        rw [early i small.le,early (i+1) small]
        exact links i small
    · intro i hi x hx
      by_cases small : i≤n
      · rw [early i small] at hx
        exact near i small x hx
      · have last : i=n+1 := by omega
        rw [last,late] at hx
        obtain ⟨t,rfl⟩ := hx
        rw [last]
        exact spatial _ (hδ t)

/-- **The h-almost monotone catenoid chain** (CM I, Corollary A.10 with its h-almost
monotone refinement). This is `catenoid_segment_chain_curve` with the centres in order along
segments (`between`). The chained curve then lies within `4B` of the segment `[c 0, c n]`.
It is monotone at scale `4B` (`catenoid_monotone_tight`). For every `h ≥ 4B` it is h-almost
monotone, in the parameter plane and as a curve in `ℝ³`. -/
theorem catenoid_monotone_segment_chain_curve {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {χ : Schoenflies.Plane → M}
    (parameter : IsOpenEmbedding χ) (rangeχ : range χ=interior K) {c : ℕ → Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : r<B) (n : ℕ)
    (thin : ∀ i≤n,∀ q,|(Y (χ q)-c i) 2|≤r/100)
    (edge : ∀ i≤n,∀ q∈frontier K,4*B<‖coordinateToEuclidean (Y q-c i)‖)
    (step : ∀ i<n,‖coordinateToEuclidean (c (i+1)-c i)‖≤B-r)
    (between : ∀ i k j, i≤k → k≤j → j≤n → c k∈segment ℝ (c i) (c j))
    {a : Schoenflies.Plane} (start : ‖coordinateToEuclidean (Y (χ a)-c 0)‖<r) :
    ∃ b : Schoenflies.Plane,‖coordinateToEuclidean (Y (χ b)-c n)‖<r ∧ ∃ γ : Path a b,
      (∀ t, ∃ w∈segment ℝ (c 0) (c n), ‖coordinateToEuclidean (Y (χ (γ t))-w)‖<4*B) ∧
      catenoid_monotone_tight (fun x => coordinateToEuclidean (Y (χ x))) (range γ) (4*B) ∧
      ∀ h, 4*B≤h →
        catenoid_monotone_param (fun x => coordinateToEuclidean (Y (χ x))) (range γ) h ∧
        catenoid_monotone_curve ((fun x => coordinateToEuclidean (Y (χ x))) '' range γ) h := by
  obtain ⟨b,hb,γ,T,rangeγ,_,pieces,links,near⟩ := catenoid_monotone_chain_pieces continuousY
    regular minimal compactK parameter rangeχ positive gap n thin edge step start
  have tight :
      catenoid_monotone_tight (fun x => coordinateToEuclidean (Y (χ x))) (range γ) (4*B) := by
    rw [rangeγ]
    refine catenoid_monotone_chain_tight (e := fun i => coordinateToEuclidean (c i)) pieces
      links ?_ ?_
    · intro i hi x hx
      show dist (coordinateToEuclidean (Y (χ x))) (coordinateToEuclidean (c i))<4*B
      rw [dist_eq_norm,← map_sub]
      exact near i hi x hx
    · intro i k j ik kj jn
      obtain ⟨α,β,hα,hβ,hαβ,hk⟩ := between i k j ik kj jn
      refine ⟨α,β,hα,hβ,hαβ,?_⟩
      show α•coordinateToEuclidean (c i)+β•coordinateToEuclidean (c j)=coordinateToEuclidean (c k)
      rw [← hk,map_add,map_smul,map_smul]
  have param (h : ℝ) (scale : 4*B≤h) :
      catenoid_monotone_param (fun x => coordinateToEuclidean (Y (χ x))) (range γ) h :=
    catenoid_monotone_tight_param tight scale
  refine ⟨b,hb,γ,?_,tight,fun h scale => ⟨param h scale,catenoid_monotone_param_image
    (coordinateToEuclidean.continuous.comp (continuousY.comp parameter.continuous))
    (param h scale)⟩⟩
  intro t
  have member : γ t∈⋃ i∈Iic n, T i := by
    rw [← rangeγ]
    exact mem_range_self t
  obtain ⟨i,hi,hT⟩ := mem_iUnion₂.mp member
  rw [mem_Iic] at hi
  exact ⟨c i,between 0 i n (Nat.zero_le i) hi le_rfl,near i hi _ hT⟩

/-- **CM I, Corollary A.10** (with `h = 4B`). The surface patch lies in the slab
`|x₃ - w₃| ≤ r/100` for `w ∈ [p,q]`, and its edge is outside the `4B`-tube about `[p,q]`.
Then a point within `r < B = h/4` of `p` is joined to a point within `r` of `q` by a curve.
The curve lies in the `4B`-tube about `[p,q]`. It is monotone at scale `4B` and h-almost
monotone for every `h ≥ 4B`, in the parameter plane and in `ℝ³`. -/
theorem catenoid_monotone_corollary_A10 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {χ : Schoenflies.Plane → M}
    (parameter : IsOpenEmbedding χ) (rangeχ : range χ=interior K) {p q : Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : r<B)
    (thin : ∀ w∈segment ℝ p q,∀ x,|(Y (χ x)-w) 2|≤r/100)
    (edge : ∀ w∈segment ℝ p q,∀ x∈frontier K,4*B<‖coordinateToEuclidean (Y x-w)‖)
    {a : Schoenflies.Plane} (start : ‖coordinateToEuclidean (Y (χ a)-p)‖<r) :
    ∃ b : Schoenflies.Plane,‖coordinateToEuclidean (Y (χ b)-q)‖<r ∧ ∃ γ : Path a b,
      (∀ t, ∃ w∈segment ℝ p q, ‖coordinateToEuclidean (Y (χ (γ t))-w)‖<4*B) ∧
      catenoid_monotone_tight (fun x => coordinateToEuclidean (Y (χ x))) (range γ) (4*B) ∧
      ∀ h, 4*B≤h →
        catenoid_monotone_param (fun x => coordinateToEuclidean (Y (χ x))) (range γ) h ∧
        catenoid_monotone_curve ((fun x => coordinateToEuclidean (Y (χ x))) '' range γ) h := by
  have gapPos : 0<B-r := sub_pos.mpr gap
  obtain ⟨n,npos,nbig⟩ : ∃ n : ℕ, 0<n ∧ ‖coordinateToEuclidean (q-p)‖≤n*(B-r) := by
    refine ⟨⌈‖coordinateToEuclidean (q-p)‖/(B-r)⌉₊+1,Nat.succ_pos _,?_⟩
    have ceil := Nat.le_ceil (‖coordinateToEuclidean (q-p)‖/(B-r))
    rw [← div_le_iff₀ gapPos]
    push_cast
    linarith
  have nReal : (0:ℝ)<n := Nat.cast_pos.mpr npos
  have c0 : AffineMap.lineMap p q (((0:ℕ):ℝ)/n)=p := by
    rw [Nat.cast_zero,zero_div]
    exact AffineMap.lineMap_apply_zero p q
  have cn : AffineMap.lineMap p q ((n:ℝ)/n)=q := by
    rw [div_self nReal.ne']
    exact AffineMap.lineMap_apply_one p q
  have onSegment : ∀ i≤n, AffineMap.lineMap p q ((i:ℝ)/n)∈segment ℝ p q := fun i hi =>
    lineMap_mem_segment ℝ p q ⟨div_nonneg (Nat.cast_nonneg i) nReal.le,
      (div_le_one nReal).mpr (Nat.cast_le.mpr hi)⟩
  have step : ∀ i<n, ‖coordinateToEuclidean (AffineMap.lineMap p q (((i+1:ℕ):ℝ)/n)-
      AffineMap.lineMap p q ((i:ℝ)/n))‖≤B-r := by
    intro i _
    have diff : AffineMap.lineMap p q (((i+1:ℕ):ℝ)/n)-AffineMap.lineMap p q ((i:ℝ)/n)=
        (1/(n:ℝ))•(q-p) := by
      rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',
        add_sub_add_right_eq_sub,← sub_smul]
      congr 1
      push_cast
      ring
    rw [diff,map_smul,norm_smul,Real.norm_of_nonneg (show (0:ℝ)≤1/(n:ℝ) by positivity),
      one_div_mul_eq_div,div_le_iff₀ nReal,mul_comm]
    exact nbig
  have between : ∀ i k j, i≤k → k≤j → j≤n → AffineMap.lineMap p q ((k:ℝ)/n)∈
      segment ℝ (AffineMap.lineMap p q ((i:ℝ)/n)) (AffineMap.lineMap p q ((j:ℝ)/n)) := by
    intro i k j ik kj _
    have first : (i:ℝ)/n≤(k:ℝ)/n := div_le_div_of_nonneg_right (Nat.cast_le.mpr ik) nReal.le
    have second : (k:ℝ)/n≤(j:ℝ)/n := div_le_div_of_nonneg_right (Nat.cast_le.mpr kj) nReal.le
    rw [← image_segment ℝ (AffineMap.lineMap p q)]
    refine mem_image_of_mem _ ?_
    rw [segment_eq_Icc (first.trans second)]
    exact ⟨first,second⟩
  obtain ⟨b,hb,γ,tube,tight,mono⟩ := catenoid_monotone_segment_chain_curve continuousY regular
    minimal compactK parameter rangeχ (c := fun i => AffineMap.lineMap p q ((i:ℝ)/n))
    positive gap n (fun i hi => thin _ (onSegment i hi)) (fun i hi => edge _ (onSegment i hi))
    step between
    (show ‖coordinateToEuclidean (Y (χ a)-AffineMap.lineMap p q (((0:ℕ):ℝ)/n))‖<r by
      rw [c0]; exact start)
  refine ⟨b,?_,γ,?_,tight,mono⟩
  · have e : ‖coordinateToEuclidean (Y (χ b)-AffineMap.lineMap p q ((n:ℝ)/n))‖<r := hb
    rw [cn] at e
    exact e
  · intro t
    obtain ⟨w,hw,bound⟩ := tube t
    have hw' : w∈segment ℝ (AffineMap.lineMap p q (((0:ℕ):ℝ)/n))
        (AffineMap.lineMap p q ((n:ℝ)/n)) := hw
    rw [c0,cn] at hw'
    exact ⟨w,hw',bound⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_monotone_chain_tight
#print axioms TwoAxisHelicoid.catenoid_monotone_chain
#print axioms TwoAxisHelicoid.catenoid_monotone_segment_chain_curve
#print axioms TwoAxisHelicoid.catenoid_monotone_corollary_A10
