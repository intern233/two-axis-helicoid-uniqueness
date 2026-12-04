import TwoAxisHelicoid.PaperFlatPlaneSecondaryScaleDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- Sample a growing family of real spatial requirements on a strictly
increasing sequence which can retain an independently specified event. -/
theorem choose_increasing_original_sample {T : Type*} {l : Filter ℕ} [l.NeBot]
    (finer : l ≤ atTop) (P : ℕ → ℕ → T → Prop) (can : ∀ i, ∀ᶠ j in l, ∃p, P i j p)
    (good : ℕ→ℕ→Prop) (event : ∀ i, ∀ᶠ j in l, good i j) :
    ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ q : ℕ→T, ∀ i, good i (k i) ∧ P i (k i) (q i) := by
  have step (i lower : ℕ) : ∃ j : ℕ, lower≤j ∧ good i j ∧ ∃p, P i j p :=
    by
    apply Filter.Eventually.exists (f:=l) (p:=fun j => lower≤j ∧ good i j ∧ ∃p, P i j p)
    filter_upwards [finer (eventually_ge_atTop lower),event i,can i] with j hj hg hp using ⟨hj,hg,hp⟩
  let k : ℕ→ℕ := Nat.rec (step 0 0).choose (fun i a => (step (i+1) (a+1)).choose)
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun i => (step (i+1) (k i+1)).choose_spec.1
  have row (i : ℕ) : good i (k i) ∧ ∃p, P i (k i) p := by
    cases i with
    | zero => exact (step 0 0).choose_spec.2
    | succ i => exact (step (i+1) (k i+1)).choose_spec.2
  exact ⟨k,inc,fun i => (row i).2.choose,fun i => ⟨(row i).1,(row i).2.choose_spec⟩⟩

/-- True exact affine heights and nearly horizontal original normals at increasing
first-scale radii produce a second family of scales with unit-radius original
points whose signed height tends to zero. The weighted normal tilt also tends to zero. -/
theorem true_height_tilt_samples_have_secondary_equatorial_scales
    {T : Type*} {l : Filter ℕ} [l.NeBot] (finer : l ≤ atTop)
    (a : ℕ→ℝ) (ap : ∀i,0<a i) (small : Tendsto a atTop (𝓝 0))
    (X : T→E3) (tilt : T→ℝ) (nonnegative : ∀q,0≤tilt q) (n:E3) (c:ℝ)
    (actual : ∀ R ε:ℝ, 0<ε → ∀ᶠ j in l, ∃q:T, R<‖a j • X q‖ ∧
      inner ℝ (a j • X q) n=c ∧ (1+‖a j • X q‖)*tilt q<ε)
    (good : ℕ→ℕ→Prop) (event : ∀ i, ∀ᶠ j in l, good i j) :
    ∃ k : ℕ→ℕ, StrictMono k ∧ ∃ q:ℕ→T, ∃ b:ℕ→ℝ,
      (∀i,good i (k i) ∧ inner ℝ (a (k i) • X (q i)) n=c) ∧
      (∀i,0<b i ∧ ‖b i • X (q i)‖=1) ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun i=>‖a (k i) • X (q i)‖) atTop atTop ∧
      Tendsto (fun i=>inner ℝ (b i • X (q i)) n) atTop (𝓝 0) ∧
      Tendsto (fun i=>(1+‖a (k i) • X (q i)‖)*tilt (q i)) atTop (𝓝 0) := by
  let e := fun i:ℕ => 1/((i:ℝ)+1)
  have ep (i:ℕ) : 0<e i := by dsimp [e]; positivity
  let P := fun (i j : ℕ) (q:T) => (i:ℝ)+1<‖a j • X q‖ ∧ inner ℝ (a j • X q) n=c ∧ (1+‖a j • X q‖)*tilt q<e i
  obtain ⟨k,inc,q,row⟩ := choose_increasing_original_sample finer P (fun i => actual _ _ (ep i)) good event
  let r := fun i => ‖a (k i) • X (q i)‖
  let b := fun i => a (k i)/r i
  have lower (i:ℕ) : (i:ℝ)+1<r i := (row i).2.1
  have one (i:ℕ) : 1≤r i := by linarith only [lower i,Nat.cast_nonneg (α:=ℝ) i]
  have rp (i:ℕ) : 0<r i := zero_lt_one.trans_le (one i)
  have top : Tendsto r atTop atTop :=
    tendsto_atTop_mono (f:=fun i:ℕ => (i:ℝ)) (fun i => by linarith only [lower i]) tendsto_natCast_atTop_atTop
  have scale (i:ℕ) : b i • X (q i)=(r i)⁻¹ • (a (k i) • X (q i)) := by
    simp only [b,smul_smul,div_eq_inv_mul]
  have u (i:ℕ) : ‖b i • X (q i)‖=1 := by
    rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rp i)),show ‖a (k i) • X (q i)‖=r i from rfl,inv_mul_cancel₀ (rp i).ne']
  have bs : Tendsto b atTop (𝓝 0) := squeeze_zero (fun i => (div_pos (ap _) (rp i)).le)
    (fun i => div_le_self (ap _).le (one i)) (small.comp inc.tendsto_atTop)
  have heights (i:ℕ) : inner ℝ (b i • X (q i)) n=(r i)⁻¹ * c := by
    rw [scale,real_inner_smul_left,(row i).2.2.1]
  have ht : Tendsto (fun i=>inner ℝ (b i • X (q i)) n) atTop (𝓝 0) := by
    simp_rw [heights]
    simpa only [zero_mul,Function.comp_apply] using ((tendsto_inv_atTop_zero.comp top).mul_const c)
  have tl : Tendsto (fun i=>(1+r i)*tilt (q i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (by positivity) (nonnegative _)) (fun i => (row i).2.2.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨k,inc,q,b,fun i=>⟨(row i).1,(row i).2.2.1⟩,fun i=>⟨div_pos (ap _) (rp i),u i⟩,bs,top,ht,tl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.choose_increasing_original_sample
#print axioms TwoAxisHelicoid.Paper.true_height_tilt_samples_have_secondary_equatorial_scales
