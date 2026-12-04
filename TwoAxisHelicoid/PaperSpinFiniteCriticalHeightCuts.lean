import TwoAxisHelicoid.PaperSpinCompactMorseDecompositionData

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function

theorem spinFiniteMorseUniformRadius {J:Type*} [Finite J] (v r:J→ℝ) (inj:Injective v) (pos:∀i,0<r i) :
    ∃δ:ℝ,0<δ ∧ δ<1 ∧ (∀i,4*δ<r i) ∧ ∀i j,i≠j → 8*δ< |v i-v j| := by
  have hrad:∀ᶠ d in 𝓝 (0:ℝ),∀i,4*d<r i:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_const.mul continuous_id).continuousAt (Iio_mem_nhds (by change 4*0<r i;simpa using pos i))
  have sep:∀ᶠ d in 𝓝 (0:ℝ),∀i j,i≠j → 8*d< |v i-v j|:=by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases eq:i=j
    · exact Eventually.of_forall (fun _ ij=>False.elim (ij eq))
    · have nz:v i-v j≠0:=sub_ne_zero.mpr (inj.ne eq)
      have ev:∀ᶠ d in 𝓝 (0:ℝ),8*d< |v i-v j|:=(continuous_const.mul continuous_id).continuousAt (Iio_mem_nhds (by change 8*0< |v i-v j|;simpa using abs_pos.mpr nz))
      exact ev.mono (fun _ h _=>h)
  have one:∀ᶠ d in 𝓝 (0:ℝ),d<1:=Iio_mem_nhds zero_lt_one
  have H:∀ᶠ d in 𝓝[>] (0:ℝ),0<d ∧ d<1 ∧ (∀i,4*d<r i) ∧ ∀i j,i≠j → 8*d< |v i-v j|:=by
    filter_upwards [self_mem_nhdsWithin,one.filter_mono nhdsWithin_le_nhds,hrad.filter_mono nhdsWithin_le_nhds,sep.filter_mono nhdsWithin_le_nhds] with d dp od rd sd
    exact ⟨dp,od,rd,sd⟩
  exact H.exists

def spinMorseHeightWalls {J:Type*} [Fintype J] (v:J→ℝ) (δ l r:ℝ) : Finset ℝ :=
  insert l (insert r ((Finset.univ.image (fun i=>v i-δ)) ∪ (Finset.univ.image (fun i=>v i+δ))))

theorem spinMorseHeightWalls_iff {J:Type*} [Fintype J] (v:J→ℝ) (δ l r b:ℝ) :
    b∈spinMorseHeightWalls v δ l r ↔ b=l ∨ b=r ∨ (∃i,v i-δ=b) ∨ (∃i,v i+δ=b) := by
  simp [spinMorseHeightWalls]

theorem spinMorseWall_outside_critical {J:Type*} [Fintype J] {v:J→ℝ} {δ l r:ℝ}
    (δp:0<δ) (low:∀i,l≤v i-δ) (high:∀i,v i+δ≤r) (sep:∀i j,i≠j → 8*δ< |v i-v j|) {b:ℝ}
    (wb:b∈spinMorseHeightWalls v δ l r) (i:J) : b≤v i-δ ∨ v i+δ≤b := by
  rcases (spinMorseHeightWalls_iff ..).mp wb with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact Or.inl (low i)
  · exact Or.inr (high i)
  · by_cases ij:i=j
    · subst j;exact Or.inl le_rfl
    · rcases lt_abs.mp (sep i j ij) with lt|lt
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · by_cases ij:i=j
    · subst j;exact Or.inr le_rfl
    · rcases lt_abs.mp (sep i j ij) with lt|lt
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

theorem spinMorseAdjacent_walls {J:Type*} [Fintype J] {v:J→ℝ} {δ l r x y:ℝ}
    (δp:0<δ) (low:∀i,l≤v i-δ) (high:∀i,v i+δ≤r) (sep:∀i j,i≠j → 8*δ< |v i-v j|)
    (wx:x∈spinMorseHeightWalls v δ l r) (wy:y∈spinMorseHeightWalls v δ l r)
    (adj:∀b∈spinMorseHeightWalls v δ l r,b∉Ioo x y) :
    (∃i,x=v i-δ ∧ y=v i+δ) ∨ ∀i,v i∉Icc x y := by
  by_cases meet:∃i,v i∈Icc x y
  · obtain ⟨i,il,ir⟩:=meet
    have left:=spinMorseWall_outside_critical δp low high sep wx i
    have right:=spinMorseWall_outside_critical δp low high sep wy i
    have le:x≤v i-δ:=left.resolve_right (by linarith)
    have ge:v i+δ≤y:=right.resolve_left (by linarith)
    have wl:v i-δ∈spinMorseHeightWalls v δ l r:=(spinMorseHeightWalls_iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))
    have wr:v i+δ∈spinMorseHeightWalls v δ l r:=(spinMorseHeightWalls_iff ..).mpr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))
    left
    exact ⟨i,le_antisymm le (le_of_not_gt (fun bad=>adj _ wl ⟨bad,by linarith⟩)),
      le_antisymm (le_of_not_gt (fun bad=>adj _ wr ⟨by linarith,bad⟩)) ge⟩
  · exact Or.inr (fun i hi=>meet ⟨i,hi⟩)

theorem spinMorseRegularGap_enlarge {J:Type*} [Finite J] (v:J→ℝ) {x y:ℝ} (away:∀i,v i∉Icc x y) :
    ∃ε:ℝ,0<ε ∧ ∀i,v i∉Icc (x-ε) (y+ε) := by
  have ev:∀ᶠ e in 𝓝 (0:ℝ),∀i,v i∉Icc (x-e) (y+e):=by
    apply Filter.eventually_all.mpr
    intro i
    by_cases lo:v i<x
    · have h:∀ᶠ e in 𝓝 (0:ℝ),e<x-v i:=Iio_mem_nhds (by linarith)
      exact h.mono (fun e he m=>by linarith [m.1])
    · have hi:y<v i:=lt_of_not_ge (fun ge=>away i ⟨le_of_not_gt lo,ge⟩)
      have h:∀ᶠ e in 𝓝 (0:ℝ),e<v i-y:=Iio_mem_nhds (by linarith)
      exact h.mono (fun e he m=>by linarith [m.2])
  have e:∀ᶠ t in 𝓝[>] (0:ℝ),0<t ∧ ∀i,v i∉Icc (x-t) (y+t):=by
    filter_upwards [self_mem_nhdsWithin,ev.filter_mono nhdsWithin_le_nhds] with t ht near
    exact ⟨ht,near⟩
  exact e.exists
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseAdjacent_walls
