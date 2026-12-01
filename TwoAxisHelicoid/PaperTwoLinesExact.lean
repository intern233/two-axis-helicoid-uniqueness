import TwoAxisHelicoid.PaperTwoLinesMeet

/-! Literal conclusions of Lemma 3.7 for the two original straight lines. -/
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Matrix
open scoped Topology ContDiff Manifold

/-- The actual half-turn formula is equivariant under any orthogonal
linear change of the ambient coordinates. -/
theorem line_half_turn_orthogonal (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (ortho : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (P A x : Fin 3 → ℝ) :
    T (horizontalLineHalfTurn P A x) =
      horizontalLineHalfTurn (T P) (T A) (T x) := by
  simp only [horizontalLineHalfTurn,map_add,map_sub,map_smul]
  rw [← T.map_sub,ortho]

/-- The half-turn about either of the two arbitrary orthogonal straight
lines on a raw paper surface preserves that surface. No end input. -/
theorem PaperSurface.orthogonal_lines_half_turns (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    horizontalLineHalfTurn P (spatialUnitVector V) '' range s.position = range s.position ∧
    horizontalLineHalfTurn Q (spatialUnitVector W) '' range s.position = range s.position := by
  let A := spatialUnitVector V
  let B := spatialUnitVector W
  have aa : A ⬝ᵥ A = 1 := spatialUnitVector_unit vne
  have bb : B ⬝ᵥ B = 1 := spatialUnitVector_unit wne
  have ab : A ⬝ᵥ B = 0 := by
    dsimp [A,B,spatialUnitVector]
    rw [smul_dotProduct,dotProduct_smul,orth,smul_zero,smul_zero]
  obtain ⟨T,ortho,_,third⟩ := oriented_frame_with_last_normal A B aa bb ab
  let F : HelicoidSpatialFrame := ⟨T,ortho,0⟩
  have in_frame (C U : Fin 3 → ℝ) (unit : U ⬝ᵥ U=1) (horiz : T U 2=0)
      (line : ∀ r : ℝ, C+r•U∈range s.position) :
      horizontalLineHalfTurn C U '' range s.position=range s.position := by
    let c : ℂ := ⟨T U 0,T U 1⟩
    have direction : T U=![c.re,c.im,0] := by
      ext j; fin_cases j <;> simp [c,horiz]
    have cnorm : ‖c‖=1 := by
      have normsq := (ortho U U).trans unit
      rw [direction] at normsq
      have csq : ‖c‖^2=1 := by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
        simpa [dotProduct,Fin.sum_univ_three] using normsq
      nlinarith [norm_nonneg c]
    have transformed (r : ℝ) : T C+r•![c.re,c.im,0]∈range (s.transport F).position := by
      obtain ⟨q,hq⟩ := line r
      refine ⟨q,?_⟩
      change 0+T (s.position q)=_
      rw [hq,map_add,map_smul,zero_add,direction]
    have preserve := halfTurn_preserves (s.transport F) (T C) c cnorm transformed
    have forward (x : Fin 3 → ℝ) (hx : x∈range s.position) :
        horizontalLineHalfTurn C U x∈range s.position := by
      obtain ⟨q,rfl⟩ := hx
      have mem : horizontalLineHalfTurn (T C) (T U) (T (s.position q))∈
          range (s.transport F).position := by
        rw [direction,← preserve]
        refine ⟨T (s.position q),?_,rfl⟩
        exact ⟨q,by change 0+T (s.position q)=_; simp⟩
      obtain ⟨r,hr⟩ := mem
      refine ⟨r,T.injective ?_⟩
      change 0+T (s.position r)=_ at hr
      rw [zero_add] at hr
      exact hr.trans (line_half_turn_orthogonal T ortho C U _).symm
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact forward x hx
    · intro x hx
      exact ⟨_,forward x hx,horizontalLineHalfTurn_involutive C U unit x⟩
  constructor
  · apply in_frame P A aa
    · rw [third,dotProduct_comm]; exact dot_self_cross A B
    · intro r
      simpa only [A,spatialUnitVector,smul_smul] using lv (r*(Real.sqrt (V ⬝ᵥ V))⁻¹)
  · apply in_frame Q B bb
    · rw [third,dotProduct_comm]; exact dot_cross_self A B
    · intro r
      simpa only [B,spatialUnitVector,smul_smul] using lw (r*(Real.sqrt (W ⬝ᵥ W))⁻¹)

/-- The two original orthogonal lines meet in exactly one spatial point,
not merely after replacing them by some normalized axes. -/
theorem PaperSurface.orthogonal_lines_intersection_singleton (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    ∃ c : Fin 3 → ℝ,
      range (fun r : ℝ => P+r•V) ∩ range (fun t : ℝ => Q+t•W)={c} := by
  obtain ⟨r,t,hit⟩ := s.orthogonal_lines_meet P Q V W vne wne orth lv lw
  refine ⟨P+r•V,?_⟩
  ext x
  constructor
  · rintro ⟨⟨r',rfl⟩,⟨t',hit'⟩⟩
    have eq : (r'-r)•V=(t'-t)•W := by
      rw [sub_smul,sub_smul]
      have h := hit'.symm
      linear_combination h-hit
    have dot := congrArg (fun z => z ⬝ᵥ V) eq
    have vv : V ⬝ᵥ V≠0 := fun h => vne (dotProduct_self_eq_zero.mp h)
    rw [smul_dotProduct,smul_dotProduct,dotProduct_comm W V,orth] at dot
    simp only [smul_eq_mul,mul_zero] at dot
    have same : r'=r := sub_eq_zero.mp ((mul_eq_zero.mp dot).resolve_right vv)
    simp [same]
  · intro hx
    have hx' : x=P+r•V := mem_singleton_iff.mp hx
    rw [hx']
    exact ⟨⟨r,rfl⟩,⟨t,hit.symm⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.orthogonal_lines_half_turns
#print axioms TwoAxisHelicoid.Paper.PaperSurface.orthogonal_lines_intersection_singleton
