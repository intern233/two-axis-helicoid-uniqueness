import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Function
open scoped Topology

/-- On a bounded radial band, proper escape in absolute physical height
and an increasing separation along the seam identify the signs of both
angular tails uniformly on the entire band. -/
theorem separated_height_escapes_on_log_band {R d : ℝ} (rn : 0≤R) (dp : 0<d) {h : ℂ → ℝ}
    (ch : ContinuousOn h ({z:ℂ | 0≤z.re} ∩ {z:ℂ | z.re≤R}))
    (step : ∀ n:ℤ, h ((n:ℂ)*(d:ℂ)*I)<h (((n+1:ℤ):ℂ)*(d:ℂ)*I))
    (bounded : ∀ H : ℝ, ∃ C : ℝ, ∀ z:ℂ, 0≤z.re → z.re≤R → |h z|≤H → |z.im|≤C)
    (H : ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ z:ℂ, 0≤z.re → z.re≤R →
      (C<z.im → H<h z) ∧ (z.im < -C → h z < -H) := by
  let D := |H|+|h 0|+1
  have dh : H<D := by dsimp [D]; linarith [le_abs_self H,abs_nonneg (h 0)]
  have dv : |h 0|<D := by dsimp [D]; linarith [abs_nonneg H]
  have dn := (abs_nonneg _).trans_lt dv
  obtain ⟨c,b⟩ := bounded D
  let C := max c 0
  have cp : 0≤C := le_max_right _ _
  have cC : c≤C := le_max_left _ _
  let band := {z:ℂ | 0≤z.re} ∩ {z:ℂ | z.re≤R}
  let U := band ∩ {z:ℂ | C<z.im}
  let L := band ∩ {z:ℂ | z.im< -C}
  have bandconv : Convex ℝ band := (convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le R)
  have uc : IsPreconnected U := (bandconv.inter (convex_halfSpace_im_gt C)).isPreconnected
  have lc : IsPreconnected L := (bandconv.inter (convex_halfSpace_im_lt (-C))).isPreconnected
  have ub (z) (hz : z∈U) : D < |h z| := lt_of_not_ge (fun e =>
    (hz.2.trans_le (le_abs_self _)).not_ge ((b z hz.1.1 hz.1.2 e).trans cC))
  have lb (z) (hz : z∈L) : D < |h z| := by
    apply lt_of_not_ge
    intro e
    have hs := (neg_le_abs z.im).trans ((b z hz.1.1 hz.1.2 e).trans cC)
    have hh : z.im< -C := hz.2
    linarith
  let orbit := fun n:ℤ => (n:ℂ)*(d:ℂ)*I
  have re (n:ℤ) : (orbit n).re=0 := by simp [orbit,mul_re,mul_im]
  have im (n:ℤ) : (orbit n).im=(n:ℝ)*d := by simp [orbit,mul_re,mul_im]
  have inb (n:ℤ) : orbit n∈band := ⟨(re n).ge,(re n).le.trans rn⟩
  have mono : StrictMono (h ∘ orbit) := strictMono_int_of_lt_succ step
  obtain ⟨n,hn⟩ := exists_nat_gt (C/d)
  have big := (div_lt_iff₀ dp).mp hn
  have nu : orbit (n:ℤ)∈U := ⟨inb _,by change C<(orbit (n:ℤ)).im; simpa only [im,Int.cast_natCast] using big⟩
  have nl : orbit (-(n:ℤ))∈L := by
    refine ⟨inb _,?_⟩
    change (orbit (-(n:ℤ))).im< -C
    rw [im,Int.cast_neg,Int.cast_natCast,neg_mul]
    exact neg_lt_neg big
  have lower : h 0 ≤ h (orbit n) := by
    simpa [comp_apply,orbit] using mono.monotone (Int.natCast_nonneg n)
  have upper : h (orbit (-(n:ℤ))) ≤ h 0 := by
    simpa [comp_apply,orbit] using mono.monotone (neg_nonpos.mpr (Int.natCast_nonneg n))
  have upos : 0<h (orbit n) := by
    by_contra! hn
    have hbad := ub _ nu
    rw [abs_of_nonpos hn] at hbad
    linarith [neg_le_abs (h 0)]
  have lneg : h (orbit (-(n:ℤ)))<0 := by
    by_contra! hn
    have hbad := lb _ nl
    rw [abs_of_nonneg hn] at hbad
    linarith [le_abs_self (h 0)]
  have us : ∀ z∈U, 0<h z := by
    rcases uc.mapsTo_Ioi_or_Iio (ch.mono inter_subset_left)
      (fun z hz => abs_pos.mp (dn.trans (ub z hz))) with yes|no
    · exact fun z hz => yes hz
    · exact (upos.asymm (no nu)).elim
  have ls : ∀ z∈L, h z<0 := by
    rcases lc.mapsTo_Ioi_or_Iio (ch.mono inter_subset_left)
      (fun z hz => abs_pos.mp (dn.trans (lb z hz))) with no|yes
    · exact (lneg.asymm (no nl)).elim
    · exact fun z hz => yes hz
  refine ⟨C,cp,?_⟩
  intro z lo hi
  constructor
  · intro hh
    have zz : z∈U := ⟨⟨lo,hi⟩,hh⟩
    simpa only [abs_of_pos (us z zz)] using dh.trans (ub z zz)
  · intro hh
    have zz : z∈L := ⟨⟨lo,hi⟩,hh⟩
    have abs := dh.trans (lb z zz)
    rw [abs_of_neg (ls z zz)] at abs
    linarith

end TwoAxisHelicoid.Paper
