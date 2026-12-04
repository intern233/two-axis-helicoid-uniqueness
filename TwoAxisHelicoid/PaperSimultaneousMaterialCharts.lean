import TwoAxisHelicoid.PaperMaterialWordCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped unitInterval

/-- Synchronize the physical chart, ordering and loop tolerances before
choosing the original index. No identification of sheets between different
original surfaces is required. -/
theorem eventually_material_word_charts {ι J : Type*} {l : Filter J}
    {o : ℂ} {Ω : Set ℂ} (G : MaterialDiskRoutes ι o Ω) (N : ℕ)
    (H : J→ℂ→Set ℝ) (P : J→ι→(ℂ→ℝ)→Prop)
    (order : ∃ δ:ℝ,0<δ ∧ ∀ᶠ j in l,MaterialTrackOrder G (H j) δ)
    (rooted : ∀ δ>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈H j o,|b|<d → ∀ i,
      Nonempty (RootedOriginalChartSheet G (H j) δ (P j) b i))
    (words : ∀ ε>0,∀ᶠ j in l,∃ D:G.Edge→ℤ,∃ A B:ℤ→ℝ,
      StrictMonoOn A (integerWordWindow D (N+1)) ∧ StrictMonoOn B (integerWordWindow D (N+1)) ∧
      (∀ s∈integerWordWindow D (N+1), A s∈H j o ∧ B s∈H j o ∧ A s<B s ∧ |A s|<ε ∧ |B s|<ε) ∧
      ∀ s∈integerWordWindow D N,∀ e:G.Edge,∃ f g:C(unitInterval,ℝ),
        f 0=A s ∧ g 0=B s ∧ f 1=A (s+D e) ∧ g 1=B (s+D e) ∧
        ∀ t,f t∈H j (G.loop e t) ∧ |f t|<ε ∧ g t∈H j (G.loop e t) ∧ |g t|<ε) :
    ∀ᶠ j in l, ∃ D:G.Edge→ℤ, Nonempty (MaterialWordCharts G N D (H j) (P j)) := by
  obtain ⟨δ,dp,ord⟩:=order
  obtain ⟨d,dep,raw⟩:=rooted δ dp
  filter_upwards [ord,raw,words (min d δ) (lt_min dep dp)] with j ordered charts rows
  obtain ⟨D,A,B,sa,sb,seeds,edges⟩:=rows
  refine ⟨D,assemble_material_word_charts G N D (H j) δ (P j) ordered A B sa sb
    (fun s hs=>(seeds s hs).2.2.1) ?_ ?_⟩
  · intro s i
    have atRoot:=seeds s.val s.property
    exact ⟨charts _ atRoot.1 (atRoot.2.2.2.1.trans_le (min_le_left _ _)) i,
      charts _ atRoot.2.1 (atRoot.2.2.2.2.trans_le (min_le_left _ _)) i⟩
  · intro s hs e
    obtain ⟨f,g,f0,g0,f1,g1,along⟩:=edges s hs e
    exact ⟨f,g,f0,g0,f1,g1,fun t=>⟨(along t).1,(along t).2.1.trans_le (min_le_right _ _),
      (along t).2.2.1,(along t).2.2.2.trans_le (min_le_right _ _)⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventually_material_word_charts
