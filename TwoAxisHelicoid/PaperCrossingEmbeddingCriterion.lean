import TwoAxisHelicoid.PaperJoinedCircleHomology

/-! Compact exteriors of embedded loops and injectivity of the global joined parametrization. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bundle CategoryTheory
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

private theorem coe_cut_nonzero {s : ℝ} (p : 0<s) (h : s<1) : (s : OrientationCircle)≠0 := by
  intro eq
  have hs : s∈Ico (0:ℝ) (0+1) := ⟨p.le,by linarith⟩
  have hz : (0:ℝ)∈Ico 0 (0+1) := by norm_num
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) hs hz).mp (by simpa using eq)
  exact p.ne' e

/-- For two embedded loops through their common marked point, compactness of a retained
closed interval in each original loop excludes it from a single actual open crossing neighborhood. -/
theorem embedded_loops_have_neighborhood_avoiding_parameter_exteriors [T2Space Y]
    (u v : C(OrientationCircle,Y)) (iu : Function.Injective u) (iv : Function.Injective v)
    (cross : u 0=v 0) (W : TopologicalSpace.Opens Y) (cw : u 0∈W) (ε : ℝ) (ep : 0<ε) :
    ∃ N : TopologicalSpace.Opens Y,u 0∈N ∧ N≤W ∧
      ∀ s∈Icc ε (1-ε),circleRealParameter u s∉N ∧ circleRealParameter v s∉N := by
  let K := circleRealParameter u '' Icc ε (1-ε) ∪ circleRealParameter v '' Icc ε (1-ε)
  have closed : IsClosed K :=
    ((isCompact_Icc.image (circleRealParameter u).continuous).union
      (isCompact_Icc.image (circleRealParameter v).continuous)).isClosed
  let N : TopologicalSpace.Opens Y := ⟨(W:Set Y)∩Kᶜ,W.isOpen.inter closed.isOpen_compl⟩
  have nz (s : ℝ) (hs : s∈Icc ε (1-ε)) := coe_cut_nonzero (ep.trans_le hs.1) (by linarith [hs.2] : s<1)
  have notin : u 0∉K := by
    rintro (⟨s,hs,e⟩|⟨s,hs,e⟩)
    · exact nz s hs (iu e)
    · exact nz s hs (iv (e.trans cross))
  exact ⟨N,⟨cw,notin⟩,fun x h=>h.1,fun s h=>⟨fun w=>w.2 (Or.inl ⟨s,h,rfl⟩),fun w=>w.2 (Or.inr ⟨s,h,rfl⟩)⟩⟩

private theorem union_inj {X : Type} {f : X → Y} {a b : Set X}
    (ia : InjOn f a) (ib : InjOn f b) (avoid : Disjoint (f '' a) (f '' b)) : InjOn f (a∪b) := by
  intro s hs t ht eq
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · exact ia hs ht eq
  · exact (Set.disjoint_left.mp avoid ⟨s,hs,rfl⟩ ⟨t,ht,eq.symm⟩).elim
  · exact (Set.disjoint_left.mp avoid ⟨t,ht,eq.symm⟩ ⟨s,hs,rfl⟩).elim
  · exact ib hs ht eq

/-- For individually embedded original loops with only their one common marked point,
it suffices that the OPEN smoothing branches avoid the retained exterior portions.
Then the actual complete global joined circle is an embedding. -/
theorem joined_circle_embedding_of_exterior_avoidance [T2Space Y]
    (u v w : C(OrientationCircle,Y)) (iu : Function.Injective u) (iv : Function.Injective v)
    (one : ∀ a b,u a=v b → a=0)
    {W : Set Y} (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) W)
    (small : R.scale<1/8)
    (joined : ∀ t∈Icc (0:ℝ) 1,w (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t))
    (avoid : ∀ t∈Ioo (-1:ℝ) 2,∀ s∈Icc (2*R.scale) (1-2*R.scale),
      R.first t≠circleRealParameter u s ∧ R.first t≠circleRealParameter v s ∧
      R.second t≠circleRealParameter u s ∧ R.second t≠circleRealParameter v s) :
    IsEmbedding w := by
  let δ := R.scale
  let A := crossingOutsideDuration δ
  let T := crossingTotalDuration δ
  let F := crossingJoinedTimeline R
  have pos : 0<δ := R.scale_pos
  have len : δ*(A+4)=1 := by unfold A crossingOutsideDuration; field_simp [pos.ne']; ring
  have a : 4<A := by
    have h : 8*δ<1 := by linarith
    by_contra! no
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr no)]
  have tt : T=2*A+6 := rfl
  have tp : 0<T := by rw [tt]; linarith
  obtain ⟨s₁,s₂,s₃,s₄⟩ := crossingJoinedTimeline_on_pieces R small (circleRealParameter_periodic u) (circleRealParameter_periodic v)
  let E₁ := Icc (0:ℝ) A
  let E₂ := Icc (A+3) (2*A+3)
  let N₁ := Ioo A (A+3)
  let N₂ := Ioo (2*A+3) T
  let J := Icc (2*δ) (1-2*δ)
  have unit {q : ℝ} (h : q∈J) : q∈Ico (0:ℝ) (0+1) := ⟨by linarith [h.1],by linarith [h.2]⟩
  have nativeInj (g : C(OrientationCircle,Y)) (ig : Function.Injective g) : InjOn (circleRealParameter g) J :=
    fun _ hs _ ht eq=>(AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (unit hs) (unit ht)).mp (ig eq)
  have l₁ (s : ℝ) (h : s∈E₁) : δ*(s+2)∈J := by
    constructor <;> nlinarith [mul_nonneg pos.le h.1,mul_nonneg pos.le (sub_nonneg.mpr h.2)]
  have l₂ (s : ℝ) (h : s∈E₂) : δ*(s-A-1)∈J := by
    constructor <;> nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h.1),mul_nonneg pos.le (sub_nonneg.mpr h.2)]
  have h₁ (s : ℝ) (h : s∈E₁) : F s=circleRealParameter u (δ*(s+2)) := s₁ s h
  have h₂ (s : ℝ) (h : s∈E₂) : F s=circleRealParameter v (δ*(s-A-1)) := s₃ s h
  have t₁ (s : ℝ) (h : s∈N₁) : s-A-1∈Ioo (-1:ℝ) 2 := ⟨by linarith [h.1],by linarith [h.2]⟩
  have t₂ (s : ℝ) (h : s∈N₂) : s-2*A-4∈Ioo (-1:ℝ) 2 := ⟨by linarith [h.1],by linarith [h.2,tt]⟩
  have n₁ (s : ℝ) (h : s∈N₁) : F s=R.first (s-A-1) := s₂ s ⟨h.1.le,h.2.le⟩
  have n₂ (s : ℝ) (h : s∈N₂) : F s=R.second (s-2*A-4) := s₄ s ⟨h.1.le,by linarith [h.2,tt]⟩
  have i₁ : InjOn F E₁ := by
    intro s hs t ht eq; rw [h₁ s hs,h₁ t ht] at eq
    have e := (nativeInj u iu) (l₁ s hs) (l₁ t ht) eq
    linarith [mul_left_cancel₀ pos.ne' e]
  have i₂ : InjOn F E₂ := by
    intro s hs t ht eq; rw [h₂ s hs,h₂ t ht] at eq
    have e := (nativeInj v iv) (l₂ s hs) (l₂ t ht) eq
    linarith [mul_left_cancel₀ pos.ne' e]
  have j₁ : InjOn F N₁ := by
    intro s hs t ht eq; rw [n₁ s hs,n₁ t ht] at eq
    have e := R.first_injective (Ioo_subset_Icc_self (t₁ s hs)) (Ioo_subset_Icc_self (t₁ t ht)) eq
    linarith
  have j₂ : InjOn F N₂ := by
    intro s hs t ht eq; rw [n₂ s hs,n₂ t ht] at eq
    have e := R.second_injective (Ioo_subset_Icc_self (t₂ s hs)) (Ioo_subset_Icc_self (t₂ t ht)) eq
    linarith
  have extDis : Disjoint (F '' E₁) (F '' E₂) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    rw [h₁ s hs,h₂ t ht] at eq
    have h := l₁ s hs
    exact coe_cut_nonzero (by linarith [h.1]) (by linarith [h.2]) (one _ _ eq.symm)
  have intDis : Disjoint (F '' N₁) (F '' N₂) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    rw [n₁ s hs,n₂ t ht] at eq
    exact Set.disjoint_left.mp R.disjoint ⟨_,Ioo_subset_Icc_self (t₁ s hs),rfl⟩ ⟨_,Ioo_subset_Icc_self (t₂ t ht),eq⟩
  have mixed : Disjoint (F '' (E₁∪E₂)) (F '' (N₁∪N₂)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    rcases hs with hs|hs <;> rcases ht with ht|ht
    · rw [h₁ s hs,n₁ t ht] at eq; exact (avoid _ (t₁ t ht) _ (l₁ s hs)).1 eq
    · rw [h₁ s hs,n₂ t ht] at eq; exact (avoid _ (t₂ t ht) _ (l₁ s hs)).2.2.1 eq
    · rw [h₂ s hs,n₁ t ht] at eq; exact (avoid _ (t₁ t ht) _ (l₂ s hs)).2.1 eq
    · rw [h₂ s hs,n₂ t ht] at eq; exact (avoid _ (t₂ t ht) _ (l₂ s hs)).2.2.2 eq
  have big := union_inj (union_inj i₁ i₂ extDis) (union_inj j₁ j₂ intDis) mixed
  have use (s : ℝ) (h : s∈Ico (0:ℝ) T) : s∈((E₁∪E₂)∪(N₁∪N₂)) := by
    by_cases h₁ : s ≤ A
    · exact Or.inl (Or.inl ⟨h.1,h₁⟩)
    by_cases h₂ : s<A+3
    · exact Or.inr (Or.inl ⟨lt_of_not_ge h₁,h₂⟩)
    by_cases h₃ : s ≤ 2*A+3
    · exact Or.inl (Or.inr ⟨le_of_not_gt h₂,h₃⟩)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge h₃,h.2⟩)
  apply (w.continuous.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  have reps (q : OrientationCircle) : ∃ s∈Ico (0:ℝ) 1,(s : OrientationCircle)=q := by
    have h : q∈(((↑) : ℝ → OrientationCircle) '' Ico (0:ℝ) (0+1)) := by rw [AddCircle.coe_image_Ico_eq]; trivial
    simpa using h
  obtain ⟨x,hx,rfl⟩ := reps x
  obtain ⟨y,hy,rfl⟩ := reps y
  rw [joined x ⟨hx.1,hx.2.le⟩,joined y ⟨hy.1,hy.2.le⟩] at eq
  have ti (z : ℝ) (h : z∈Ico (0:ℝ) 1) : T*z∈Ico (0:ℝ) T :=
    ⟨mul_nonneg tp.le h.1,by simpa using mul_lt_mul_of_pos_left h.2 tp⟩
  exact congrArg (fun z : ℝ=>(z : OrientationCircle)) (mul_left_cancel₀ tp.ne' (big (use _ (ti x hx)) (use _ (ti y hy)) eq))

end TwoAxisHelicoid.Paper
