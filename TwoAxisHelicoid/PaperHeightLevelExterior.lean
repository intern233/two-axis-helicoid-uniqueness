import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

private theorem horizontal_fiber_values_closed {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} (cw : Continuous W) {c : ℝ}
    (ck : ∀ L : ℝ,IsCompact {x : M | (W x).re=c ∧ |(W x).im|≤L}) :
    IsClosed {y : ℝ | ∃ x : M, (W x).re=c ∧ (W x).im=y} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  let L := |y|+1
  let V := (fun x : M => (W x).im) '' {x : M | (W x).re=c ∧ |(W x).im|≤L}
  have cv : IsCompact V := (ck L).image (continuous_im.comp cw)
  have absent : y∉V := by
    rintro ⟨x,hx,eq⟩
    exact hy ⟨x,hx.1,eq⟩
  have near : ∀ᶠ t in 𝓝 y, |t|<L := (isOpen_lt continuous_abs continuous_const).mem_nhds (by dsimp [L]; linarith)
  filter_upwards [cv.isClosed.isOpen_compl.mem_nhds absent,near] with t nt lt
  rintro ⟨x,hx,eq⟩
  exact nt ⟨x,⟨hx,by simpa [eq] using lt.le⟩,eq⟩

/-- An end with an open height coordinate away from a bounded boundary
and compact bounded segments of each individual height level covers the
entire exterior once its two horizontal arms go in opposite directions.
There is no uniform-in-height properness hypothesis. -/
theorem height_image_contains_exterior_of_levelwise_compact {M : Type*} [TopologicalSpace M]
    {W : M→ℂ} (cw : Continuous W) {B : ℝ}
    (op : ∀ p : M, B<‖W p‖ → Set.range W∈𝓝 (W p))
    (ck : ∀ c L : ℝ,IsCompact {x : M | (W x).re=c ∧ |(W x).im|≤L})
    (arms : ∀ c L : ℝ, (∃ x : M,(W x).re=c ∧ L<(W x).im) ∧
       (∃ x : M,(W x).re=c ∧ (W x).im<L)) :
    ∀ z : ℂ,2*B<‖z‖ → z∈Set.range W := by
  intro z large
  let c := z.re
  let F := {t : ℝ | ∃ x : M,(W x).re=c ∧ (W x).im=t}
  have cf : IsClosed F := horizontal_fiber_values_closed cw (ck c)
  have cover {t : ℝ} (far : B < |c| ∨ B < |t|) : t∈interior F ∪ Fᶜ := by
    by_cases ht : t∈F
    · left
      obtain ⟨p,hp,eq⟩ := ht
      have big : B<‖W p‖ := by
        rcases far with a|b
        · exact a.trans_le (by simpa [hp] using Complex.abs_re_le_norm (W p))
        · exact b.trans_le (by simpa [eq] using Complex.abs_im_le_norm (W p))
      let line (u : ℝ) := (c:ℂ)+(u:ℂ)*I
      have cl : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
      have val : line t=W p := by apply Complex.ext <;> simp [line,hp,eq]
      have inN : ∀ᶠ s in 𝓝 t,line s∈Set.range W :=
        cl.continuousAt.preimage_mem_nhds (val ▸ op p big)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [inN] with v hv
      obtain ⟨q,hq⟩ := hv
      exact ⟨q,by simp [hq,line],by simp [hq,line]⟩
    · exact Or.inr ht
  have full {S : Set ℝ} (cs : IsPreconnected S) (far : ∀ t∈S, B < |c| ∨ B < |t|)
      (pt : (S ∩ F).Nonempty) : S ⊆ F := by
    have dis : Disjoint (interior F) Fᶜ := disjoint_compl_right.mono_left interior_subset
    rcases cs.subset_or_subset isOpen_interior cf.isOpen_compl dis (fun t ht=>cover (far t ht)) with yes|no
    · exact yes.trans interior_subset
    · rcases pt with ⟨t,ht,hf⟩; exact (no ht hf).elim
  obtain ⟨⟨up,hu,plus⟩,_⟩ := arms c B
  obtain ⟨_,⟨dn,hd,minus⟩⟩ := arms c (-B)
  have st : z.im∈F := by
    by_cases hc : B < |c|
    · exact full isPreconnected_univ (fun _ _ => Or.inl hc)
        ⟨(W up).im,mem_univ _,up,hu,rfl⟩ (mem_univ _)
    have ti : B < |z.im| := by
      have tri := norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*I)
      rw [re_add_im] at tri
      simp only [norm_real,Real.norm_eq_abs,norm_mul,norm_I,mul_one] at tri
      dsimp [c] at hc
      linarith [le_of_not_gt hc]
    rcases lt_abs.mp ti with high | low
    · exact full isPreconnected_Ioi (fun _ hh=>Or.inr ((show B<_ from hh).trans_le (le_abs_self _)))
        ⟨(W up).im,plus,up,hu,rfl⟩ high
    · have hit : z.im∈Iio (-B) := by change z.im< -B; linarith
      exact full isPreconnected_Iio (fun t hh => Or.inr (by linarith [neg_le_abs t,show t< -B from hh]))
        ⟨(W dn).im,minus,dn,hd,rfl⟩ hit
  obtain ⟨p,r,i⟩ := st
  exact ⟨p,Complex.ext r i⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.height_image_contains_exterior_of_levelwise_compact
