import TwoAxisHelicoid.PaperPhysicalOrderedPathLifts
import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
import Mathlib.Data.Set.Card
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Function
open scoped Topology ContDiff RealInnerProductSpace

private theorem reflected_band_endpoints {F : Set ℝ} (symm : ∀ x ∈ F, -x ∈ F)
    {l r : ℝ} (low : l ≤ 0) (high : 0 ≤ r) (lh : l ∈ F) (rh : r ∈ F)
    (finiteL : ({x : ℝ | x ∈ Icc l 0 ∧ x ∈ F}).Finite)
    (finiteR : ({x : ℝ | x ∈ Icc 0 r ∧ x ∈ F}).Finite)
    (count : Nat.card {x : ℝ | x ∈ Icc l 0 ∧ x ∈ F} = Nat.card {x : ℝ | x ∈ Icc 0 r ∧ x ∈ F}) :
    r = -l := by
  let D (u : ℝ) := {x : ℝ | x ∈ Icc 0 u ∧ x ∈ F}
  let E : {x : ℝ | x ∈ Icc l 0 ∧ x ∈ F} ≃ D (-l) := {
    toFun := fun x => ⟨-x.1,⟨neg_nonneg.mpr x.2.1.2,neg_le_neg x.2.1.1⟩,symm _ x.2.2⟩
    invFun := fun x => ⟨-x.1,⟨by linarith only [x.property.1.2],neg_nonpos.mpr x.2.1.1⟩,symm _ x.2.2⟩
    left_inv := fun x => Subtype.ext (neg_neg _)
    right_inv := fun x => Subtype.ext (neg_neg _) }
  have fl : (D (-l)).Finite := by
    let : Finite {x : ℝ | x ∈ Icc l 0 ∧ x ∈ F} := finiteL
    exact Finite.of_equiv _ E
  have eq : (D r).ncard = (D (-l)).ncard := count.symm.trans (Nat.card_congr E)
  have less {x y : ℝ} (lt : x < y) (yp : 0 ≤ y) (yh : y ∈ F) (fin : (D y).Finite) :
      (D x).ncard < (D y).ncard := by
    apply Set.ncard_lt_ncard _ fin
    refine ssubset_iff_subset_ne.mpr ⟨fun _ h => ⟨⟨h.1.1,h.1.2.trans lt.le⟩,h.2⟩,?_⟩
    intro same
    have hy : y ∈ D y := ⟨⟨yp,le_rfl⟩,yh⟩
    rw [←same] at hy
    exact lt.not_ge hy.1.2
  rcases lt_trichotomy r (-l) with h | h | h
  · exact False.elim ((less h (neg_nonneg.mpr low) (symm _ lh) fl).ne eq)
  · exact h
  · exact False.elim ((less h high rh finiteR).ne eq.symm)

/-- For a based projected loop with a symmetric base fiber, an outgoing
material lift from height zero and the reverse of another such lift have
opposite return heights. The whole band between the two actual tracks
is counted in the original embedded surface. -/
theorem reversing_a_based_material_loop_negates_its_endpoint_on_a_reflection_symmetric_height_fiber
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Ω : Set ℂ} (op : IsOpen Ω) (X V : ℂ → E3) (Y N : M → E3)
    (embed : IsClosedEmbedding Y) (sx : ContDiffOn ℝ ∞ X Ω) (sv : ContDiffOn ℝ ∞ V Ω)
    (cn : Continuous N) (chart : ∀ p : M, let e := chartAt ℂ p
      ContDiffAt ℝ ∞ (Y ∘ e.symm) (e p) ∧ Injective (fderiv ℝ (Y ∘ e.symm) (e p)) ∧
        ∀ w, ⟪fderiv ℝ (Y ∘ e.symm) (e p) w,N p⟫ = 0)
    (γ : C(unitInterval,ℂ)) (loop : γ 1 = γ 0) (inside : ∀ t, γ t ∈ Ω)
    (symm : ∀ b : ℝ, X (γ 0)+b • V (γ 0) ∈ range Y → X (γ 0)+(-b) • V (γ 0) ∈ range Y)
    (u v : C(unitInterval,ℝ)) (u0 : u 0 = 0) (v1 : v 1 = 0)
    (uh : ∀ t, X (γ t)+u t • V (γ t) ∈ range Y) (vh : ∀ t, X (γ t)+v t • V (γ t) ∈ range Y)
    (angle : ∀ t b, b ∈ uIcc (u t) (v t) → ∀ p, X (γ t)+b • V (γ t) = Y p → ⟪V (γ t),N p⟫ ≠ 0) :
    u 1 = -(v 0) := by
  let F (t : unitInterval) := {b : ℝ | X (γ t)+b • V (γ t) ∈ range Y}
  have f1 : F 1 = F 0 := by dsimp [F]; rw [loop]
  have tracks (f : C(unitInterval,ℝ)) (hit : ∀ t, f t ∈ F t)
      (inB : ∀ t, f t ∈ uIcc (u t) (v t)) (t : unitInterval) :
      ∃ p, X (γ t)+f t • V (γ t) = Y p ∧ ⟪V (γ t),N p⟫ ≠ 0 := by
    obtain ⟨p,ep⟩ := hit t
    exact ⟨p,ep.symm,angle _ _ (inB t) _ ep.symm⟩
  have TU := tracks u uh (fun _ => left_mem_uIcc)
  have TV := tracks v vh (fun _ => right_mem_uIcc)
  have count (f g : C(unitInterval,ℝ)) (hf : ∀ t, f t ∈ F t) (hg : ∀ t, g t ∈ F t)
      (lt : ∀ t, f t < g t) (band : ∀ t, Icc (f t) (g t) ⊆ uIcc (u t) (v t)) :
      let B := fun t => {x : ℝ | x ∈ Icc (f t) (g t) ∧ x ∈ F t}
      (B 0).Finite ∧ (B 1).Finite ∧ Nat.card (B 0) = Nat.card (B 1) := by
    intro B
    obtain ⟨_,cover,fin⟩ := physical_normal_strip_finite_cover op X V Y N embed sx sv cn chart
      γ.continuous inside f.continuous g.continuous lt hf hg (fun t b hb p hp => angle t b (band t hb) p hp)
    let line : Path (0:unitInterval) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩
    exact transported_strip_height_count B cover fin line
  rcases lt_trichotomy (u 0) (v 0) with h | h | h
  · have lt := (physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart
        γ.continuous inside u.continuous v.continuous TU TV 0).2 h
    obtain ⟨start,finish,cnt⟩ := count u v uh vh lt (fun t => (uIcc_of_le (lt t).le) ▸ Subset.rfl)
    dsimp only at start finish cnt
    rw [u0] at start cnt
    rw [v1,f1] at finish cnt
    have hl : u 1 ≤ 0 := v1 ▸ (lt 1).le
    have hr : 0 ≤ v 0 := u0 ▸ h.le
    have memU : u 1 ∈ F 0 := f1 ▸ uh 1
    have equal := reflected_band_endpoints symm hl hr memU (vh 0) finish start cnt.symm
    linarith only [equal]
  · have eq := (physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart
        γ.continuous inside u.continuous v.continuous TU TV 0).1 h
    rw [congrFun eq 1,v1,←h,u0,neg_zero]
  · have lt := (physical_normal_tracks_agree_or_keep_order op X V Y N embed sx sv cn chart
        γ.continuous inside v.continuous u.continuous TV TU 0).2 h
    obtain ⟨start,finish,cnt⟩ := count v u vh uh lt (fun t => (uIcc_of_ge (lt t).le) ▸ Subset.rfl)
    dsimp only at start finish cnt
    rw [u0] at start cnt
    rw [v1,f1] at finish cnt
    have hl : v 0 ≤ 0 := u0 ▸ h.le
    have hr : 0 ≤ u 1 := v1 ▸ (lt 1).le
    have memU : u 1 ∈ F 0 := f1 ▸ uh 1
    exact reflected_band_endpoints symm hl hr (vh 0) memU start finish cnt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reversing_a_based_material_loop_negates_its_endpoint_on_a_reflection_symmetric_height_fiber
