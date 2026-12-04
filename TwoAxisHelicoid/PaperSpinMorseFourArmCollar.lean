import TwoAxisHelicoid.PaperSpinCriticalBandLocalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped ContDiff

def spinMorseCrossRadius (z : ℂ) : ℝ := max |z.re| |z.im|
def spinMorseArmSign (b : Bool) : ℝ := if b then 1 else -1

def spinMorseArmPoint (i : Bool × Bool) (r : ℝ) : ℂ :=
  ⟨spinMorseArmSign i.1*r,spinMorseArmSign i.2*r⟩

theorem spinMorseArm_abs_sign (b : Bool) : |spinMorseArmSign b|=1 := by cases b <;> norm_num [spinMorseArmSign]
theorem spinMorseArm_sign_sq (b : Bool) : spinMorseArmSign b ^2=1 := by cases b <;> norm_num [spinMorseArmSign]
theorem spinMorseArmRadius (i : Bool × Bool) (r : ℝ) (hr : 0≤r) : spinMorseCrossRadius (spinMorseArmPoint i r)=r := by
  simp [spinMorseCrossRadius,spinMorseArmPoint,abs_mul,spinMorseArm_abs_sign,abs_of_nonneg hr]

def spinMorseFourArmBand (l r : ℝ) : Set ℂ :=
  {z | z.re^2=z.im^2 ∧ spinMorseCrossRadius z∈Ioo l r}

theorem spinMorseFourArmBand_abs {l r : ℝ} {z : ℂ} (h : z∈spinMorseFourArmBand l r) :
    |z.re|=|z.im| ∧ spinMorseCrossRadius z=|z.re| := by
  have eq := (sq_eq_sq_iff_abs_eq_abs z.re z.im).mp h.1
  exact ⟨eq,by rw [spinMorseCrossRadius,eq,max_self]⟩

theorem spinMorseArm_sign_read (v : ℝ) : spinMorseArmSign (decide (0<v))*|v|=v := by
  by_cases h : 0<v
  · simp [spinMorseArmSign,h,abs_of_pos h]
  · simp [spinMorseArmSign,h,abs_of_nonpos (le_of_not_gt h)]

theorem spinMorseArm_read_sign (b : Bool) {r : ℝ} (hr : 0<r) : decide (0<spinMorseArmSign b*r)=b := by
  cases b <;> simp [spinMorseArmSign,hr,hr.le]

theorem spinMorseArmSign_continuousOn {P : Type*} [TopologicalSpace P] {g : P→ℝ}
    (hg : Continuous g) (nz : ∀ p,g p≠0) : Continuous (fun p=>decide (0<g p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : 0<g p
  · have H : ∀ᶠ y in 𝓝 p, 0<g y := hg.continuousAt (Ioi_mem_nhds h)
    apply (continuousAt_const (y:=true)).congr_of_eventuallyEq
    filter_upwards [H] with y hy
    simp [hy]
  · have hp := lt_of_le_of_ne (le_of_not_gt h) (nz p)
    have H : ∀ᶠ y in 𝓝 p, g y<0 := hg.continuousAt (Iio_mem_nhds hp)
    apply (continuousAt_const (y:=false)).congr_of_eventuallyEq
    filter_upwards [H] with y hy
    simp [not_lt_of_gt hy]

def spinMorseFourArmHomeomorph (l r : ℝ) (hl : 0≤l) : (Bool × Bool) × Ioo l r ≃ₜ spinMorseFourArmBand l r where
  toFun v := ⟨spinMorseArmPoint v.1 v.2.1,by
    refine ⟨?_,?_⟩
    · change (spinMorseArmSign v.1.1*v.2.1)^2=(spinMorseArmSign v.1.2*v.2.1)^2
      simp [mul_pow,spinMorseArm_sign_sq]
    · rw [spinMorseArmRadius _ _ (hl.trans v.2.2.1.le)]
      exact v.2.2⟩
  invFun z := ((decide (0<z.1.re),decide (0<z.1.im)),⟨spinMorseCrossRadius z.1,z.2.2⟩)
  left_inv v := by
    have hr := hl.trans_lt v.2.2.1
    exact Prod.ext (Prod.ext (spinMorseArm_read_sign _ hr) (spinMorseArm_read_sign _ hr)) (Subtype.ext (spinMorseArmRadius _ _ hr.le))
  right_inv z := by
    obtain ⟨same,eq⟩ := spinMorseFourArmBand_abs z.2
    apply Subtype.ext
    apply Complex.ext
    · change spinMorseArmSign (decide (0<z.1.re))*spinMorseCrossRadius z.1=z.1.re
      rw [eq,spinMorseArm_sign_read]
    · change spinMorseArmSign (decide (0<z.1.im))*spinMorseCrossRadius z.1=z.1.im
      rw [eq,same,spinMorseArm_sign_read]
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (Complex.equivRealProdCLM.symm ∘ fun v : (Bool × Bool) × Ioo l r=>(spinMorseArmSign v.1.1*v.2.1,spinMorseArmSign v.1.2*v.2.1))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    have cs : Continuous spinMorseArmSign := continuous_of_discreteTopology
    exact ((cs.comp (continuous_fst.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)).prodMk
      ((cs.comp (continuous_snd.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have cr : Continuous (fun z : spinMorseFourArmBand l r=>z.1.re) := Complex.continuous_re.comp continuous_subtype_val
    have ci : Continuous (fun z : spinMorseFourArmBand l r=>z.1.im) := Complex.continuous_im.comp continuous_subtype_val
    have pos (z : spinMorseFourArmBand l r) : 0 < |z.1.re| := (spinMorseFourArmBand_abs z.2).2 ▸ hl.trans_lt z.2.2.1
    have cs := spinMorseArmSign_continuousOn cr (fun z=>abs_pos.mp (pos z))
    have ct := spinMorseArmSign_continuousOn ci (fun z=>abs_pos.mp ((spinMorseFourArmBand_abs z.2).1 ▸ pos z))
    exact (cs.prodMk ct).prodMk ((cr.abs.max ci.abs).subtype_mk _)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseFourArmHomeomorph
