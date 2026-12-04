import TwoAxisHelicoid.PaperUniformClosedLoopTracking
import TwoAxisHelicoid.PaperFiniteSheetContinuation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped unitInterval Topology

/-- A seed sufficiently close to zero can be continued along the entire
specified path at the requested accuracy. The original finite subdivision
and all eventual indices are independent of the chosen seed. -/
theorem compact_path_height_continuation {J:Type*} {l:Filter J}
    (hit:J→unitInterval→ℝ→Prop)
    (near:∀ t:unitInterval,∃ U:Set unitInterval,IsOpen U ∧ t∈U ∧
      ∀ K:Set unitInterval,IsCompact K → K⊆U → ∀ ε>0,∃ d:ℝ,0<d ∧
        ∀ᶠ j in l,∀ a∈K,∀ b:ℝ,|b|<d → hit j a b →
          ∃ g:unitInterval→ℝ,ContinuousOn g K ∧ g a=b ∧ ∀ w∈K,|g w|<ε ∧ hit j w (g w)) :
    ∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b:ℝ,|b|<d → hit j 0 b →
      ∃ g:C(unitInterval,ℝ),g 0=b ∧ ∀ w,|g w|<ε ∧ hit j w (g w) := by
  classical
  choose U op inside win using near
  obtain ⟨t,t0,mon,⟨n,last⟩,sub⟩:=exists_monotone_Icc_subset_open_cover_unitInterval
    (c:=U) op (fun a _=>mem_iUnion.mpr ⟨a,inside a⟩)
  have build (m:ℕ) : ∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b:ℝ,|b|<d → hit j 0 b →
      ∃ g:unitInterval→ℝ,ContinuousOn g (Icc 0 (t m)) ∧ g 0=b ∧ ∀ w∈Icc 0 (t m),|g w|<ε ∧ hit j w (g w) := by
    induction m with
    | zero =>
      intro ε ep
      refine ⟨ε,ep,Eventually.of_forall (fun j b bs h=>⟨fun _=>b,continuousOn_const,rfl,?_⟩)⟩
      intro w hw
      have eq:w=0:=le_antisymm (hw.2.trans_eq t0) hw.1
      exact ⟨bs,eq ▸ h⟩
    | succ m ih =>
      intro ε ep
      obtain ⟨z,cell⟩:=sub m
      let K:=Icc (t m) (t (m+1))
      have inc:=mon (Nat.le_succ m)
      have start:t m∈K:=⟨le_rfl,inc⟩
      obtain ⟨δ,dp,after⟩:=win z K isCompact_Icc cell ε ep
      obtain ⟨d,pos,before⟩:=ih (min ε δ) (lt_min ep dp)
      refine ⟨d,pos,?_⟩
      filter_upwards [before,after] with j hj sj
      intro b bs hb
      obtain ⟨g,cg,g0,old⟩:=hj b bs hb
      have endpt:=old (t m) ⟨bot_le,le_rfl⟩
      obtain ⟨f,cf,fg,more⟩:=sj (t m) start (g (t m)) (endpt.1.trans_le (min_le_right _ _)) endpt.2
      let h:=fun w=>if w≤t m then g w else f w
      have left (w:unitInterval) (hw:w≤t m):h w=g w:=ite_eq_left hw
      have right (w:unitInterval) (hw:t m≤w):h w=f w:=by
        rcases hw.eq_or_lt with eq|strict
        · subst w;exact (left _ le_rfl).trans fg.symm
        · exact ite_eq_right strict.not_ge
      have c1:ContinuousOn h (Icc 0 (t m)):=cg.congr fun w hw=>left w hw.2
      have c2:ContinuousOn h K:=cf.congr fun w hw=>right w hw.1
      have cc:=c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
      change ContinuousOn h (Icc 0 (t m)∪Icc (t m) (t (m+1))) at cc
      rw [Icc_union_Icc_eq_Icc (show (0:unitInterval)≤t m from bot_le) inc] at cc
      refine ⟨h,cc,(left _ bot_le).trans g0,?_⟩
      intro w hw
      by_cases le:w≤t m
      · rw [left w le]
        obtain ⟨bound,ok⟩:=old w ⟨hw.1,le⟩
        exact ⟨bound.trans_le (min_le_left _ _),ok⟩
      · have lt:=lt_of_not_ge le
        rw [right w lt.le]
        exact more w ⟨lt.le,hw.2⟩
  intro ε ep
  obtain ⟨d,dp,event⟩:=build n ε ep
  refine ⟨d,dp,event.mono ?_⟩
  intro j hj b bs bh
  obtain ⟨g,cg,g0,good⟩:=hj b bs bh
  have full:Icc 0 (t n)=univ:=by rw [last n le_rfl];exact Icc_bot_top
  rw [full] at cg good
  exact ⟨⟨g,continuousOn_univ.mp cg⟩,g0,fun w=>good w (mem_univ w)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_path_height_continuation
