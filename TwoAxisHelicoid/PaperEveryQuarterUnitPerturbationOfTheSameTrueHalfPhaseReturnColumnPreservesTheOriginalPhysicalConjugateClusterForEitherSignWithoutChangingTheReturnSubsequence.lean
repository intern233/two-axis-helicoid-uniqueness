import TwoAxisHelicoid.PaperTheHerglotzReturnOrbitEscapeOnTheTrueExteriorHornWorksForBothSignedFullTurnsAndKeepsTheOriginalPhysicalPhaseAndIndex
import TwoAxisHelicoid.PaperEveryTrueMaterialPatchMappingIntoOneEmbeddedHarmonicDiskHasAnActualSingleValuedContinuousDiskParameterOnItsOpenDomainAndEverySmoothSeedLiftsSmoothly
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_fixed_halfphase_return_column_lies_in_its_true_signed_exterior_horn
    (B A L k:ℝ)(_ap:0<A)(lp:0<L)(kn:k≠0)(i:ℕ):signedMaterialHalfTurnColumn B L k i∈signedMaterialHorn B A k:=by
  let z:=signedMaterialHalfTurnColumn B L k i
  have re:z.re=B+L:=by simp [z,signedMaterialHalfTurnColumn,Complex.mul_re]
  have im:z.im=k*((i:ℝ)+1/2):=by simp [z,signedMaterialHalfTurnColumn,Complex.mul_im]
  have n:0<(i:ℝ)+1/2:=by positivity
  have neg:-(B+L-B)^2/A^2≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  by_cases up:0<k
  · change z∈signedMaterialHorn B A k
    simp only [signedMaterialHorn,up,ite_true]
    change B<z.re ∧ -(z.re-B)^2/A^2<z.im
    exact ⟨by rw [re];linarith,by rw [re,im];exact neg.trans_lt (mul_pos up n)⟩
  · have kd:k<0:=lt_of_le_of_ne (le_of_not_gt up) kn
    change z∈signedMaterialHorn B A k
    simp only [signedMaterialHorn,up,ite_false,Set.mem_preimage]
    change B<(starRingEnd ℂ z).re ∧ -((starRingEnd ℂ z).re-B)^2/A^2<(starRingEnd ℂ z).im
    rw [Complex.conj_re,Complex.conj_im,re,im]
    exact ⟨by linarith,by nlinarith [mul_neg_of_neg_of_pos kd n]⟩
/-- The corrected half-phase lifts use the original material return numbers. A perturbation of norm at most one quarter stays in the corresponding original one-turn angular window for either sign of k. -/
theorem the_original_physical_conjugate_recurrence_under_bounded_radial_and_unit_phase_displacements_survives_every_quarter_unit_displacement_of_the_same_signed_halfphase_return_column
    (Y E:ℂ→E3)(φ:E3→ℝ)(Ω:Set ℂ)(B L k v:ℝ)(large:1/4<B+L)(turn:1≤|k|)(j:ℕ→ℕ)
    (agree:∀z∈Ω,0≤z.im/k→E z=Y z)
    (cluster:∀{S:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤S ∧ t i∈Icc (0:ℝ) 1)→
      Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v))
    (c:ℕ→ℂ)(room:∀i,c i∈Ω)(near:∀i,‖c i-signedMaterialHalfTurnColumn B L k i‖≤1/4):
    Tendsto (fun i=>φ (E (c (j i)))) atTop (𝓝 v):=by
  have kn:k≠0:=by intro e;rw [e,abs_zero] at turn;linarith
  let u(i:ℕ):ℝ:=(c i).re
  let t(i:ℕ):ℝ:=(c i).im/k-(i:ℝ)
  have r(i:ℕ):|u i-(B+L)|≤1/4:=by simpa [u,signedMaterialHalfTurnColumn,Complex.mul_re] using (Complex.abs_re_le_norm _).trans (near i)
  have ang(i:ℕ):|(c i).im-k*((i:ℝ)+1/2)|≤1/4:=by simpa [signedMaterialHalfTurnColumn,Complex.mul_im] using (Complex.abs_im_le_norm _).trans (near i)
  have tr(i:ℕ):|t i-1/2|≤1/4:=by
    have eq:t i-1/2=((c i).im-k*((i:ℝ)+1/2))/k:=by dsimp only [t];field_simp;ring
    rw [eq,abs_div,div_le_iff₀ (abs_pos.mpr kn)]
    linarith [ang i]
  have ok(i:ℕ):0<u i ∧ u i≤B+L+1 ∧ t i∈Icc (0:ℝ) 1:=by
    obtain ⟨ra,rb⟩:=abs_le.mp (r i)
    obtain ⟨ta,tb⟩:=abs_le.mp (tr i)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have pin(i:ℕ):(⟨u i,k*((i:ℝ)+t i)⟩:ℂ)=c i:=by
    apply Complex.ext
    · rfl
    · change k*((i:ℝ)+((c i).im/k-(i:ℝ)))=(c i).im
      field_simp
      ring
  have pos(i:ℕ):0≤(c i).im/k:=by have m:0≤t i:=(ok i).2.2.1;dsimp only [t] at m;linarith [Nat.cast_nonneg i (α:=ℝ)]
  have result:=cluster u t ok
  exact result.congr (fun i=>by rw [pin,agree _ (room _) (pos _)])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_physical_conjugate_recurrence_under_bounded_radial_and_unit_phase_displacements_survives_every_quarter_unit_displacement_of_the_same_signed_halfphase_return_column
