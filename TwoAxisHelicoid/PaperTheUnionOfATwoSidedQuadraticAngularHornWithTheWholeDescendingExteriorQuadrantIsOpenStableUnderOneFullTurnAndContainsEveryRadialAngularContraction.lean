import TwoAxisHelicoid.PaperEachQuadraticAngularHornContainsAllUnitLogarithmicNeighborhoodsOfAnEntireTranslatedStrictlySuperlinearParabolicWedge
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
def primarySignedAngularDomain (L k:ℝ):Set ℂ:=
  (primaryQuadraticAngularHorn L)∪{z|4*L<z.re ∧ 0<z.im/k}
theorem primarySignedAngularDomain_open (L k:ℝ):IsOpen (primarySignedAngularDomain L k):=
  (primaryQuadraticAngularHorn_open L).union ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k)))
theorem primarySignedAngularDomain_real {L k:ℝ}{z:ℂ}(hz:z∈primarySignedAngularDomain L k):4*L<z.re:=hz.elim (fun h=>h.1) (fun h=>h.1)
theorem primarySignedAngularDomain_on_axis {L k u:ℝ}(lp:0<L)(hu:4*L<u):(u:ℂ)∈primarySignedAngularDomain L k:=by
  left;constructor
  · exact hu
  · change |(0:ℝ)|<u^2/(80*L^2)
    have up:0<u:=by linarith
    rw [abs_zero];positivity

theorem primarySignedAngularDomain_turn {L k:ℝ}(kn:k≠0){z:ℂ}(hz:z∈primarySignedAngularDomain L k):z+k • I∈primarySignedAngularDomain L k:=by
  have re:(z+k • I).re=z.re:=by simp
  have im:(z+k • I).im=z.im+k:=by simp
  have shift:(z.im+k)/k=z.im/k+1:=by rw [add_div,div_self kn]
  by_cases pos:0<(z.im+k)/k
  · right;exact ⟨re ▸ primarySignedAngularDomain_real hz,im ▸ pos⟩
  have a:z.im/k≤-1:=by rw [shift] at pos;linarith
  have w:z∈primaryQuadraticAngularHorn L:=hz.elim id (fun h=>by linarith only [h.2,a])
  left
  refine ⟨re ▸ w.1,?_⟩
  change |(z+k • I).im|<(z+k • I).re^2/(80*L^2)
  rw [re,im]
  apply lt_of_le_of_lt _ w.2
  have compare:|(z.im+k)/k|≤|z.im/k|:=by rw [shift,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];linarith
  simpa only [abs_div] using (div_le_div_iff_of_pos_right (abs_pos.mpr kn)).mp (by simpa only [abs_div] using compare)

theorem primarySignedAngularDomain_contract {L k:ℝ}(lp:0<L){z:ℂ}(hz:z∈primarySignedAngularDomain L k)(t:unitInterval):
    (⟨z.re,t.val*z.im⟩:ℂ)∈primarySignedAngularDomain L k:=by
  rcases hz with horn|pos
  · left;refine ⟨horn.1,?_⟩
    change |t.val*z.im|<z.re^2/(80*L^2)
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt horn.2
  · rcases eq_or_lt_of_le t.property.1 with zt|tp
    · have eq:(⟨z.re,t.val*z.im⟩:ℂ)=(z.re:ℂ):=by apply Complex.ext <;> simp [←zt]
      rw [eq];exact primarySignedAngularDomain_on_axis lp pos.1
    · right;exact ⟨pos.1,by change 0<t.val*z.im/k;rw [mul_div_assoc];exact mul_pos tp pos.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.primarySignedAngularDomain_turn
#print axioms TwoAxisHelicoid.Paper.primarySignedAngularDomain_contract
