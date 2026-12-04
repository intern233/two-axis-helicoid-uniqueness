import TwoAxisHelicoid.PaperRawBufferedOrderedSheets
import TwoAxisHelicoid.PaperDoubleNormalConstantOnLeaf
import TwoAxisHelicoid.PaperActualGlobalDoubleDiskGraphs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval

/-- A genuinely double regular leaf supplies the two original seeds itself.
The finite integer cutoff and every incident tracked edge are nonvacuous
at every index in a single eventual set of the original blowdown. -/
theorem BlowdownRegularAtlas.double_leaf_supplies_buffered_material_sheets
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z)) →
      let X:=coordinateToEuclidean ∘ Y
      let V:=euclideanUnitChartNormal Y
      ∀ {ι:Type} [Fintype ι] [DecidableEq ι],∀ o∈Ω,∀ γ:ι→C(unitInterval,ℂ),
        (∀ i,γ i 0=o) → (∀ i,γ i 1=o) → (∀ i t,γ i t∈Ω) →
        ∀ n:ℕ,∀ ε>0,∀ᶠ j in (l:Filter ℕ),
          let Z:=fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)
          let H:=fun z=>{t:ℝ|X z+t • V z∈range Z}
          let hit:=fun i (g:C(unitInterval,ℝ))=>∀ t,g t∈H (γ i t)
          ∃ D:ι→ℤ,let w:=bufferedMaterialAmplitude n D
          (∑' s:ℤ,w s^2=1) ∧ (∀i,∑' s:ℤ,(w s-w (s+D i))^2≤2/((n:ℝ)+1)) ∧
          ∃ E G:ℤ→ℝ,E 0<G 0 ∧
            StrictMonoOn E (integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)) ∧
            StrictMonoOn G (integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1)) ∧
            (∀ s∈integerWordWindow D (Fintype.card ι*n+Fintype.card ι+1),E s∈H o ∧ G s∈H o ∧ E s<G s ∧ |E s|<ε ∧ |G s|<ε) ∧
            ∀ s:ℤ,∀ i,w s≠0 ∨ w (s+D i)≠0 → ∃ u v:C(unitInterval,ℝ),u 0=E s ∧ v 0=G s ∧ u 1=E (s+D i) ∧ v 1=G (s+D i) ∧
              hit i u ∧ hit i v ∧ ∀ t,u t<v t ∧ |u t|<ε ∧ |v t|<ε := by
  classical
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom ι fin de o inside γ at0 at1 paths n ε ep
  let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
  let X:=coordinateToEuclidean ∘ Y
  let V:=euclideanUnitChartNormal Y
  obtain ⟨d,dp,material⟩:=A.original_ordered_sheets_realize_buffered_amplitudes
    hN_cont hN_unit hN_perp hfiner regular hits outside reg F Ω op sf geom o inside γ at0 at1 paths n ε ep
  have atRoot:HasDoubleNormalSheets s N a l S L x:=
    (A.double_sheet_equiv_throughout_actual_leaf hN_cont hN_unit hN_perp hfiner regular hits outside p.mem_leaf).mpr double
  have atO:HasDoubleNormalSheets s N a l S L (F o).position:=
    (A.double_sheet_equiv_throughout_actual_leaf hN_cont hN_unit hN_perp hfiner regular hits outside (F o).mem_leaf).mp atRoot
  have regO:=A.leaf_subset_regular reg (F o).mem_leaf
  let nv:=euclideanUnitChartNormal (A.patches (F o).position regO).position 0
  have sign:V o=nv ∨ V o= -nv:=A.cover_chart_normal_at_center reg F o (sf o inside) (geom o inside).2
  have phys:X o=(F o).position:=surfaceEuclidean_toCartesian _
  filter_upwards [material,A.double_sheet_gives_fixed_center_hits hN_cont hN_unit hN_perp hfiner regular hits outside regO atO d dp] with j data seeds
  obtain ⟨D,unit,drift,produce⟩:=data
  obtain ⟨p,q,b,c,ord,bs,cs,bq,cq⟩:=seeds
  let Z:=fun (q:s.carrier)=>a j • coordinateToEuclidean (s.position q)
  change Z p=(F o).position+b • nv at bq
  change Z q=(F o).position+c • nv at cq
  have realPair:∃ b c:ℝ, b<c ∧ |b|<d ∧ |c|<d ∧ X o+b • V o∈range Z ∧ X o+c • V o∈range Z:=by
    rcases sign with plus|minus
    · exact ⟨b,c,ord,bs,cs,⟨p,by rw [phys,plus];exact bq⟩,⟨q,by rw [phys,plus];exact cq⟩⟩
    · exact ⟨-c,-b,neg_lt_neg ord,by simpa only [abs_neg] using cs,by simpa only [abs_neg] using bs,
        ⟨q,by simpa only [phys,minus,neg_smul,smul_neg,neg_neg] using cq⟩,
        ⟨p,by simpa only [phys,minus,neg_smul,smul_neg,neg_neg] using bq⟩⟩
  obtain ⟨b,c,ord,bs,cs,hb,hc⟩:=realPair
  obtain ⟨E,G,E0,G0,rest⟩:=produce b hb c hc bs cs ord
  exact ⟨D,unit,drift,E,G,by rwa [E0,G0],rest⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.double_leaf_supplies_buffered_material_sheets
